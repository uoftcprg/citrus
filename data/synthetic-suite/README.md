# citrus synthetic instances

243 SAT instances of symmetric combinatorial problems whose statement has cardinality
constraints. Every instance comes as two files:

* a **CNF**, in which the cardinality constraints are encoded (PySAT `CardEnc`), and
* a **KNF**, the same problem with the cardinality constraints kept as they are stated.

The answer of every instance follows from a counting argument or a known extremal value, not
from a solver. In the runs of the project no solver answer contradicts it.

| Folder | Instances | |
|---|---:|---|
| `cnf/`, `knf/` | 217 | the set "Synthetic" of the project's tables: 15 families, 168 unsatisfiable and 49 satisfiable |
| `order-encoding/cnf/`, `order-encoding/knf/` | 26 | the parameter sets whose constraints are all at-most-one, written once more in the order encoding (18 unsatisfiable, 8 satisfiable). The project reports them only in its tables per encoding; they are not among the 217. |

`instances.csv` has one row per instance: set, name, family, parameters, encoding, expected
answer, variables and clauses of the CNF, number of problem variables, number of cardinality
constraints and of plain clauses in the KNF, a description, and the paths of the two files.
`gen.py` is the generator.

## The 15 families

Eight families were chosen for the project as symmetric problems with large cardinality
constraints (116 instances):

| Family | Parameters | Problem | Instances | UNSAT | SAT |
|---|---|---|---:|---:|---:|
| `cardmatrix` | m n r c | m x n 0/1 matrix with every row sum >= r and every column sum <= c (with r = 1: pigeonhole with holes of capacity c). | 34 | 28 | 6 |
| `turan` | n r edges | Graph on n vertices without a clique K_r and with at least a given number of edges (Turan's theorem). | 18 | 14 | 4 |
| `covering` | v k t b | Covering design C(v,k,t) with at most b blocks. | 14 | 10 | 4 |
| `domset` | graph n k | Dominating set of size <= k in the rook's graph or the hypercube. | 14 | 10 | 4 |
| `php` | m n | Pigeonhole: m pigeons in n holes, at most one pigeon per hole. | 10 | 8 | 2 |
| `zarank` | m n ones | m x n 0/1 matrix without an all-ones 2x2 submatrix and with at least a given number of ones (Zarankiewicz problem). | 10 | 8 | 2 |
| `code` | n d k | Binary code of length n and minimum distance d with at least k words. | 8 | 6 | 2 |
| `ekr` | n k size | Intersecting family of k-subsets of [n] with at least a given number of members (Erdos-Ko-Rado). | 8 | 6 | 2 |
| | | | **116** | **90** | **26** |

Seven families are modelled on families of the Global Benchmark Database (`sgen`,
`tseitin-formulas`, `long-learned-clauses`, `coloring`, `scheduling`). The GBD files are not
used: the instances are generated here on symmetric structures (101 instances):

| Family | Parameters | Problem | Instances | UNSAT | SAT |
|---|---|---|---:|---:|---:|
| `coloring` | graph n k | k-colouring of queen, Mycielski and Kneser graphs. | 23 | 15 | 8 |
| `sched` | n p m T | n jobs of p time units on m identical machines, all finished by time T. | 19 | 15 | 4 |
| `evencol` | graph k l sub | Even colouring (Markstrom): exactly half of the edges at every vertex of a torus or triangular torus are chosen. | 17 | 15 | 2 |
| `pmatch` | graph k l | Perfect matching in a torus or triangular torus. | 13 | 11 | 2 |
| `sgen` | n seed | After sgen1 (Spence): two splits of the variables into groups of four, at most two true per group of the first, at most two false per group of the second. | 13 | 11 | 2 |
| `roundrobin` | n r | Round robin with n teams in r rounds. | 9 | 5 | 4 |
| `tseitin` | graph k l odd | Tseitin formula on a torus. It has no cardinality constraint. | 7 | 6 | 1 |
| | | | **101** | **78** | **23** |

The sizes of each family were chosen around the point where CaDiCaL 2.2.0 alone stops
solving it, with short exploratory runs of three configurations of the project (CaDiCaL alone,
and CaDiCaL after satsuma's lex-leader clauses on the CNF and on the KNF). The satisfiable
instances sit right at the threshold (as many pigeons as holes, exactly the Turan number of
edges, and so on). The set is therefore built to show differences between such
configurations; it does not say how often instances like these occur. With the project's
limit of 3600 s CaDiCaL alone solves 155 of the 217 instances, and every instance of four
families (`evencol`, `domset`, `roundrobin`, `ekr`).

The order-encoding set has 11 `coloring`, 6 `pmatch`, 5 `php` and 4 `roundrobin` instances.

## Names and encodings

A file is named `<family>-<parameters>-<encoding>`: `cardmatrix-13-12-2-2-seqcounter` is the
13 x 12 matrix with row sums >= 2 and column sums <= 2, encoded with the sequential counter.

| Encoding | Instances | |
|---|---:|---|
| `seqcounter` | 99 | sequential counter; every parameter set that has a cardinality constraint |
| `totalizer` | 99 | totalizer; the same 99 parameter sets |
| `kmtotalizer`, `cardnetwrk` | 3 + 3 | three parameter sets in two more encodings |
| `direct` | 6 | no auxiliary variable: one clause per smallest violating set (for at-most-one the pairwise encoding) |
| (none) | 7 | the `tseitin` instances, which have nothing to encode |
| `order` | 26 | the order encoding (PySAT's `ladder`), in `order-encoding/` |

## File formats

**CNF**: DIMACS. The comment lines give the description, the expected answer, the encoding and
`problem variables: 1..N`: variables 1 to N belong to the problem, all larger ones are
auxiliary variables of the encoding.

**KNF**: the format that satsuma reads with `--knf` and that ALK-Extract's `cnf2knf` writes.
The header is `p knf <variables> <constraints>`. A line `k <b> <literals> 0` says that at
least b of the literals are true ("at most c of x1..xn" is written as "at least n - c of
-x1..-xn"); every other line is a clause. Only the problem variables occur. The header keeps
the variable count of the CNF, so that a tool that adds variables does not reuse one of the
encoding. Constraints that are a clause anyway (at least one, at most n - 1) are written as
clauses. The KNF files are the input of the project's "Oracle" configurations, the CNF files
the input of all others.

## Generating the instances again

`gen.py` needs Python 3 and PySAT (`python-sat`; the files here were written with version
1.9.dev22 under Python 3.12).

    python gen.py list                    # the families and their parameters (three of the
                                          # 18, vcover, capset and bibd, are not in this set)
    python gen.py suite DIR               # the 116 instances of the first eight families
    python gen.py suite-gbd DIR           # the 101 instances of the other seven
    python gen.py suite-order DIR         # the 26 instances in the order encoding
    python gen.py php 12 11 seqcounter    # one instance, CNF on standard output

A suite command writes one folder per instance with `orig.cnf` (the CNF), `oracle.knf` (the
KNF) and `meta.json`. Generated again on 24 Nov 2026, all 243 CNF and all 243 KNF files came
out identical to the ones here.
