import UltimateL_WoodinGHMinimumDown
import UltimateL_WoodinGHGeneratorHull
import UltimateL_WoodinGHOriginalRootFromSeedPoint
import UltimateL_WoodinGHLimitOD
import UltimateL_WoodinGHFixedTest

/-! For a fixed real-set seed, the existence of a named root (of
*any* formula) is equivalent to the original real being OD in that
seed model. Changing the formula never helps enter that model: the
canonical decoder already works. We do not identify the defining
ordinal or the formula across the original and replacement levels. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1600000 in
theorem gh_point_od_in_seed_of_named_graph {w R B S x f g I E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (br : M.MemberSubset B R)
    (t : Seed (M:=M) B R S) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (er : M.MemberSubset E R) (named : La_d S E)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let j := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let r := t.real Z
  let D : L.Domain := ⟨E,named⟩
  obtain ⟨y,yr,rfl⟩ := (e.full r x).mp xr
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r:=r) real
  obtain rfl : w=v.val := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hv.1)
  obtain ⟨a,b,ii⟩ := kc_index_exists_l W hv.1
  obtain ⟨rfl,rfl⟩ := gh_index_unique Z idx (ii.image_l W Z e.map e.inj e.full hv.1)
  let args : Fin 3 → L.Domain := fun i => [y,a,b].get i
  have eqv : e.map ∘ args = (fun i => [e.map y,e.map a,e.map b].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have imm := rt_truth_of_full_real_set e (A:=D) (R:=r) (ghTraceReal φ cl) args
  rw [eqv] at imm
  obtain ⟨_,_,_,_,_,wf,_,_,_,ar,seed,⟨st,ready⟩,point⟩ :=
    (gh_trace_native_decoder_iff W (E:=D) hv (gh_relative_dc_of_dc Z real dc br t v hv.1)
      ii yr (fun u hu => er u.val hu) φ cl).mp (imm.mpr yes)
  obtain ⟨i,fi⟩ := ZF.fseq_space_exists_l (kp_pair_l k) W hv.1 v
  have mi := gh_degree_minimum_down Z W e (v:=v) (r:=r) real hv finite fi mn
  exact ⟨y,rfl,gh_od_of_ready_limit W hv fi mi ar seed wf.transitive st ready
    (gh_native_original_defined_on W wf.transitive cl point)⟩

theorem gh_seed_point_iff_named_root {w R θ B S x I : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S) (xr : M.mem x R)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I) :
    (∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y) ↔
    (∃ φ : Formula 1 2, φ.FreeClosed ∧ GhNamedOriginalRoot Z R θ S x φ) := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  constructor
  · rintro ⟨y,eq,h⟩
    exact ⟨decode,decode_closed,gh_named_original_root_of_seed_point Z real dc th br t xr idx
      decode decode_closed ⟨y,eq,gh_decode_at_od (la_model_zf_l S Z t.transitive) h⟩⟩
  rintro ⟨φ,cl,r⟩
  obtain ⟨E,er,es,p⟩ := (gh_named_original_root_iff_alternative_graph Z real dc th br t xr idx φ cl).mp r
  exact gh_point_od_in_seed_of_named_graph Z real dc br t xr idx finite mn er es φ cl p

theorem gh_canonical_root_of_any_named_root {w R θ B S x I : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S) (xr : M.mem x R)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (r : GhNamedOriginalRoot Z R θ S x φ) :
    GhNamedOriginalRoot Z R θ S x decode := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨y,eq,h⟩ := (gh_seed_point_iff_named_root Z real dc th br t xr finite mn).mpr ⟨φ,cl,r⟩
  exact gh_named_original_root_of_seed_point Z real dc th br t xr idx
    decode decode_closed ⟨y,eq,gh_decode_at_od (la_model_zf_l S Z t.transitive) h⟩

#print axioms gh_point_od_in_seed_of_named_graph
#print axioms gh_seed_point_iff_named_root
#print axioms gh_canonical_root_of_any_named_root
end UltimateL.Intro.RankMarker
