# Can a nonabelian group of odd order have any prescribed odd number of conjugacy classes above three?

## Original statement

For every odd integer $t>3$, does there exist a finite nonabelian group $G$ of odd order with exactly $t$ conjugacy classes?

## Source or original work

D. MacHale posed the question. The Formal Conjectures authors supplied a Lean statement. The math-research project of SohaibAli9 reports a computer-assisted positive answer in five ranges and provides Lean proofs for two restricted ranges.

## Definitions and assumptions

The group may depend on $t$. Count conjugacy classes of elements, including the identity class. Both $t$ and the order of $G$ must be odd.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Formal Conjectures, Kourovka Problem 20.51

https://raw.githubusercontent.com/google-deepmind/formal-conjectures/d15c47a642bebdff9ff0ffced02d8726cb7b7213/FormalConjectures/Kourovka/20_51.lean

File SHA-256: ae602892b1d9e1088586be1359125cadbb8ff7661a9f9c7159cf286f981ccabc

Formal Conjectures, Kourovka 20.51, question at lines 33 to 34 and declaration at lines 37 to 40

Is it true that for every odd integer $t > 3$ there exists a finite non-abelian group $G$ of odd
order with exactly $t$ conjugacy classes?
