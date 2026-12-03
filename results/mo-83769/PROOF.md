# The pro-algebraic completion of the free semigroup on one generator has the stated positive-integer and pro-algebraic group decomposition

Over an algebraically closed field, the pro-algebraic completion of the positive integers under addition has the stated semigroup decomposition into the positive integers and the pro-algebraic completion of the additive group of integers.

## Proof

A compatible point of the positive semigroup completion assigns an element to each finite-dimensional algebraic image. At a finite image the generating element has a finite initial segment of positive powers and a stable group part. Use the cut idempotents to distinguish these two pieces and the compatible gluing maps to compare cuts. If any initial-segment coordinate occurs, compatibility fixes a single positive integer and the point is evaluation at that integer. Otherwise all coordinates are in the stable group parts and the point is exactly compatible data for the group completion of the integers. Conversely both types of data give compatible points. Multiplication within each part is the original operation, and on mixed pairs it acts through the integer image in the group part.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030002/results/mo-83769) at revision `fdf6236534cb52012ed1dbcaac3180918a2e33e4`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/83769).
