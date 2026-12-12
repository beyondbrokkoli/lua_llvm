use super::*;

impl<'a> IrLowerer<'a> {
    pub(super) fn lower_index_key(&mut self, key: &Expr) -> Result<TableKey, LowerError> {
        if let Expr::String { value: s, .. } = key {
            let r = self.next_reg();
            self.emit(bridges::str_key_const(
                Reg::new(r),
                crate::abi::str_key_of_bytes(s.as_bytes()),
            ));
            return Ok(TableKey::Str(Reg::new(r)));
        }
        let owner = self
            .instance_chain
            .first()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        let lane = *self.shape.instances[&owner]
            .index_key_lanes
            .get(&key.id())
            .expect(
                "an index key carries no recorded lane — the checker \
                 records every dynamic key's lane on the OUTERMOST \
                 extent's record",
            );
        match lane {
            KeyLane::Str => {
                let TypedReg { reg, .. } = self.lower_expr(key, None)?;
                let s = str_lane(reg)?;
                let r = self.next_reg();
                self.emit(bridges::str_key(Reg::new(r), s));
                Ok(TableKey::Str(Reg::new(r)))
            }
            KeyLane::Int => {
                let base = self.surface.index_base();
                if (matches!(key, Expr::Integer { .. }) || base != 0)
                    && let Some(v) = crate::shape::const_key_value(key, base)
                {
                    let r = self.next_reg();
                    self.emit(bridges::load_int(Reg::new(r), v));
                    return Ok(TableKey::Int(Reg::new(r)));
                }
                let TypedReg { reg, .. } = self.lower_expr(key, None)?;
                let reg = int_of(reg)?;
                if base == 0 {
                    return Ok(TableKey::Int(reg));
                }
                let c = self.next_reg();
                self.emit(bridges::load_int(Reg::new(c), base));
                let r = self.next_reg();
                self.num3(bridges::sub, r, reg, Reg::new(c));
                Ok(TableKey::Int(Reg::new(r)))
            }
        }
    }

    pub(super) fn elem_face_of(&self, obj: &Expr) -> Result<Ty, LowerError> {
        let owner = self
            .instance_chain
            .first()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        let elem = self.shape.instances[&owner]
            .access_elems
            .get(&obj.id())
            .cloned()
            .expect(
                "a table access carries no recorded elem face — the \
                 checker records every access base's elem face on the \
                 OUTERMOST extent's record",
            );
        Ok(elem)
    }
}
