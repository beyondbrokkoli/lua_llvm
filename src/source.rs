use std::fmt;
use std::path::Path;

pub struct SourceFile {
    path: String,
    text: String,
    newlines: Vec<usize>,
}

#[derive(Debug)]
pub struct ReadError {
    pub path: String,
    pub source: std::io::Error,
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.source)
    }
}

impl ReadError {
    pub fn render(&self) -> String {
        let cwd = std::env::current_dir()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|_| "unknown".to_string());
        format!(
            "alm compiler error: Failed to read source file '{}'\n  Current directory: {cwd}\n  System error: {}",
            self.path, self.source
        )
    }
}

impl SourceFile {
    pub fn new(path: impl Into<String>, text: impl Into<String>) -> Self {
        let text = text.into();
        let newlines = text
            .bytes()
            .enumerate()
            .filter(|(_, b)| *b == b'\n')
            .map(|(i, _)| i)
            .collect();
        SourceFile {
            path: path.into(),
            text,
            newlines,
        }
    }

    pub fn read(path: impl AsRef<Path>) -> Result<Self, ReadError> {
        let path = path.as_ref();
        let display = path.display().to_string();
        let text = std::fs::read_to_string(path).map_err(|source| ReadError {
            path: display.clone(),
            source,
        })?;
        Ok(Self::new(display, text))
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn line_of(&self, off: usize) -> usize {
        1 + self.newlines.partition_point(|&n| n < off)
    }

    pub fn line_col(&self, off: usize) -> (usize, usize) {
        let line = self.line_of(off);
        let bol = if line == 1 {
            0
        } else {
            self.newlines[line - 2] + 1
        };
        (line, off - bol + 1)
    }
}
