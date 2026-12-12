use crate::ir::{BlockId, Instr, IrProgram};

pub(super) struct SeamPlan {
    numbers: Vec<Vec<Option<usize>>>,
}

impl SeamPlan {
    pub(super) fn number(&self, block: BlockId, ii: usize) -> usize {
        self.numbers[block][ii].expect("the seam plan numbered every table-seam instruction")
    }
}

pub(super) fn plan_seams(program: &IrProgram) -> SeamPlan {
    let mut numbers: Vec<Vec<Option<usize>>> = program
        .blocks
        .iter()
        .map(|b| vec![None; b.instrs.len()])
        .collect();
    let mut probe = 0usize;
    for block in &program.blocks {
        for (ii, instr) in block.instrs.iter().enumerate() {
            match instr.view() {
                Instr::TableSetFast { .. } => {
                    assert!(
                        ii == block.instrs.len() - 1,
                        "a fast store must end its block (the lowerer \
                         owns the continuation) — block {} carries one \
                         at index {} that is not last",
                        block.id,
                        ii
                    );
                    numbers[block.id][ii] = Some(probe);
                    probe += 1;
                }
                Instr::TableGet(_)
                | Instr::TableGetTrap(_)
                | Instr::TableGetTrapStore(_)
                | Instr::TableSet { .. }
                // Card 29: the exit seal is a table seam too — it
                // emits header-field traffic and takes its own
                // numbering slot like any other table instruction.
                // Card 30: the border seal rides the same law.
                | Instr::TableSpanSeal { .. }
                | Instr::TableBorderSeal { .. } => {
                    numbers[block.id][ii] = Some(probe);
                    probe += 1;
                }
                _ => {}
            }
        }
    }
    SeamPlan { numbers }
}

pub(super) fn assert_labels_closed(ir: &str) {
    let mut defined: Vec<&str> = Vec::new();
    let mut referenced: Vec<&str> = Vec::new();
    for line in ir.lines() {
        if let Some(name) = line.strip_suffix(':')
            && is_label_name(name)
        {
            defined.push(name);
        } else if line.starts_with(' ') {
            scan_label_refs(line, &mut referenced);
        }
    }
    for name in &referenced {
        assert!(
            defined.contains(name),
            "IR emitter label desync: a br/phi names block '{name}', \
             which the module never emits — the emitters and the block \
             model disagree (see SeamPlan in backend.rs)"
        );
    }
}

fn is_label_name(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' || c == '$' || c == '.' => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$' || c == '.')
}

fn is_label_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '$' || c == '.'
}

fn scan_label_refs<'a>(line: &'a str, out: &mut Vec<&'a str>) {
    let mut rest = line;
    while let Some(i) = rest.find("label %") {
        rest = &rest[i + "label %".len()..];
        let end = rest.find(|c: char| !is_label_char(c)).unwrap_or(rest.len());
        out.push(&rest[..end]);
        rest = &rest[end..];
    }
    let mut rest = line;
    while let Some(i) = rest.find(", %") {
        rest = &rest[i + ", %".len()..];
        let end = rest.find(|c: char| !is_label_char(c)).unwrap_or(rest.len());
        if rest[end..].starts_with(" ]") {
            out.push(&rest[..end]);
        }
        rest = &rest[end..];
    }
}
