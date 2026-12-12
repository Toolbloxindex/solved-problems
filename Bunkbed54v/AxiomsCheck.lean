module

public import Bunkbed54v.Statements
public import Bunkbed54v.Faces
public import Bunkbed54v.Drawing

@[expose] public section

/-! Audit the public results together with the interfaces between the model,
the transition table and the arithmetic certificates. -/
open Bunkbed

#print axioms edge_bijection
#print axioms edge_count
#print axioms sample_size
#print axioms three_posts
#print axioms open_sub
#print axioms fixed_posts
#print axioms horizontal
#print axioms selected_iff
#print axioms run_fits
#print axioms both_fits
#print axioms transfer_sum
#print axioms transfer_sound
#print axioms Table.seed_ok
#print axioms Table.transition
#print axioms Buffer.scan_sound
#print axioms Buffer.solve_count
#print axioms EvalH.evaluated
#print axioms EvalP.evaluated
#print axioms hSize
#print axioms pSize
#print axioms hConnected
#print axioms hCounts
#print axioms pCounts
#print axioms hGap
#print axioms pGap
#print axioms hViolation
#print axioms pViolation
#print axioms hProbability
#print axioms pProbability
#print axioms hProbabilityGap
#print axioms pProbabilityGap
#print axioms Planar.connected
#print axioms Planar.rotation_exact
#print axioms Planar.rotation_nodup
#print axioms Planar.successor
#print axioms Planar.dart_count
#print axioms Planar.faceMap_spec
#print axioms Planar.same_face
#print axioms Planar.face_count
#print axioms Planar.euler
#print axioms Planar.planar_certificate
#print axioms Planar.Drawing.injective
#print axioms Planar.Drawing.vertex_clear
#print axioms Planar.Drawing.no_crossing
#print axioms Planar.Drawing.straight_line
