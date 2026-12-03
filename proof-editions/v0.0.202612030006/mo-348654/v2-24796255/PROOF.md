# A counterexample to deforming commuting sphere symplectomorphisms to the identity

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/348654) (2019).

**Counterexample.** There are two commuting diffeomorphisms of the unit two-sphere preserving its standard area form, each of order different from two, for which there is no continuous path to the identity pair through commuting symplectomorphisms in the smooth topology. In the checked formulation the maps act by radial extension on three-space, and all spatial derivatives on the punctured space vary continuously along a path.

## Proof

Let $R_x,R_y$ denote the half-turns about two perpendicular horizontal axes. They commute. Let $T_t$ rotate each horizontal latitude by angle $t z$, where $z$ is its height on the unit sphere. This is a smooth area-preserving diffeomorphism. Longitude increases by a smooth function of height, preserving the area form in longitude and height coordinates, and the rotation formula extends smoothly at both poles. The radial extension fixes the radius and preserves the volume form $r^2\,dr\wedge\omega$, with $\omega$ the sphere’s area form, so its derivative has determinant one off the origin. Each horizontal half-turn reverses both the latitude height and the sense of rotation about the vertical axis, so it commutes with $T_t$. The pair $(R_xT_1,R_yT_1)$ commutes and neither map has order two because its square is $T_2$, which rotates the latitude of height $1/2$ by one radian. The path with $t$ decreasing from one to zero joins the pair to $(R_x,R_y)$ within commuting pairs. It suffices to rule out a path from the latter pair to the identity pair.

Use the space of ordered triples of distinct points of $S^2$. The vectors from the first point to the second and third are linearly independent, since a line meets the sphere in at most two points. Gram–Schmidt gives an oriented orthonormal frame. This continuous construction is equivariant under rotations. Pull back the double cover by unit quaternions of the oriented-frame space along this frame map to obtain a double cover of the triple space. Every sphere diffeomorphism acts on triples. A path of such actions starting at the identity lifts to the cover from the identity by the covering homotopy property. If two actions commute at every parameter, their lifts commute: the two compositions are lifts of the same homotopy and agree at time zero.

Choose one triple and all triples obtained from it by rotations. On this orbit the frame map identifies its lifted orbit with the connected unit-quaternion sphere. A lift of $R_x$ on that orbit acts by left multiplication by one of the two unit quaternions over that half-turn, namely $\pm i$ after choosing axes. The choice of sign is constant by connectedness. Similarly a lift of $R_y$ acts by $\pm j$. These two left multiplications do not commute because $ij=-ji$. A path of commuting pairs from the identity to the half-turns would give commuting lifts and contradict this calculation. This completes the proof for the twisted pair.

## Lean statements

- `OMA.S_mo_348654.main` states the proposed path in the smooth topology of radial extensions. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-348654/statement.lean).
- `OMA.disproof` constructs the pair and proves the obstruction with the quaternion cover of frames. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-348654/proof.lean).
