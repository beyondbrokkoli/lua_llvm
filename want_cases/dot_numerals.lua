-- Card 76 · the dot-needs-digits numerals — a leading dot (`.5`,
-- `.5e-1`) and a trailing dot (`5.`, `1.e3`) lex as ONE Float literal.
-- Pre-card `.5` died 'Expected expression' at the Dot token, `5.`
-- 'expected a name after '.'', and `1.e3` a TYPE error (dot access on
-- Integer) — the dot handed to the field-access token and the digits
-- to the Integer rule.
--
-- The pin's surface is the both-Luas-agree face only: non-integral
-- values. The integral-valued spellings (`5.` -> lua5.4 5.0 / luajit 5,
-- `1.e3` -> 1000.0 / 1000, `.5e1` -> 5.0 / 5) ride the ORACLE's
-- integral-float split and stay out of the pin (the 2E10 lesson, Card
-- 75). `1..5`/`5..5` are 'malformed number' in BOTH Luas and now die
-- alm's parser syntax error the same way (the adjacent-Float munch) —
-- pinned in dot_numerals_malformed; `.5..6`/`1...5` land on the
-- String-only concat refusal's class, the same class as the spaced
-- spelling. A Float table key is the key law's refusal, not the
-- lexer's face — it stays out of this pin.
--
-- Faces covered: the bare leading dot (.5, .25), the leading dot with
-- an exponent tail (.5e-1), the trailing dot with an exponent tail
-- (1.e-3), the unary-minus face (-.5), and the arithmetic face
-- (5. + .5).
print(.5)
print(.25)
print(.5e-1)
print(1.e-3)
print(-.5)
print(5. + .5)
