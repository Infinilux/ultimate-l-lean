import UBScaleCoordinateLimit
import UltimateL_WoodinGHRealSplit
import UltimateL_WoodinGHFixedSplit
import UltimateL_TreeComplement
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing UltimateL.Intro.WeakCollapse UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Definitionally the repository's GhIndividuallyUBScale in
UltimateL_WoodinGHTraceScaleJoin. Uses its literal GhSplit and
ScaleCoordinateLimit. -/
def GhSourceCertificate (w R B : M.Domain) : Prop :=
  ∃ κ S V F Y : M.Domain, M.IsOrdinal κ ∧ M.IsFunctionSpace J S w κ ∧ M.IsSetFunctionFromTo J V B S ∧
    ScaleCoordinateLimit w κ B V ∧ Fn0_d w Y F ∧
    (∀ i A, Rd_entry_d i A F → M.MemberSubset A R ∧ UniversalBaire (M:=M) w R A) ∧
    ∀ i A d x y g h a b, Rd_entry_d i A F → M.mem d R → M.mem x B → M.mem y B →
      GhSplit Z w d x y → Rd_entry_d x g V → Rd_entry_d y h V → Rd_entry_d i a g → Rd_entry_d i b h →
        (M.mem d A ↔ a=b ∨ M.mem a b)

set_option maxHeartbeats 6000000 in
theorem gh_source_certificate {w R B : M.Domain}
    (pc : Wd_proper_d J) (real : Baire_d J w R)
    (count : ∃ host : Nat → M.Domain, Function.Surjective host)
    (sub : M.MemberSubset B R) (ub : UniversalBaire (M:=M) w R B) :
    GhSourceCertificate C w R B := by
  have hB : AllTreeTests Z w B := (treeBaire_iff C real).mp ((theorem32_exact C real sub).mp ub)
  obtain ⟨f,g,clock⟩ := gh_clock_exists Z real.1
  have digits : GhDigits Z w f g := ⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩
  have ff := fn0_of_function_l K clock.turns.left.1
  have gf := fn0_of_function_l K clock.turns.right.1
  obtain ⟨Λ,Y,F,T,oΛ,pair,fs,tree,proj,source⟩ :=
    measured_source_split_ub_comparisons_l C pc real count (high_complement_of_ub_tests C pc real hB) ff gf
  have realB y (yB : M.mem y B) := fn0_of_function_l K ((real.2 y).mp (sub y yB))
  obtain ⟨D,η,G,prod,oη,gFn,readG⟩ := actual_norm_graph Z real.1 oΛ pair fs
    (fun y yB => (proj y (realB y yB)).mpr yB)
  obtain ⟨S,V,space,vf,bundle⟩ := norm_bundle Z prod gFn
  obtain ⟨P,Cmp,pow,cmpFn,readCmp⟩ := actual_split_ub_comparison_table Z real ff gf source
  have limit := actual_bundled_scale_coordinate_limit C real.1 oΛ pair fs proj realB readG bundle space vf
  refine ⟨η,S,V,Cmp,P,oη,space,vf,limit,fn0_of_function_l K cmpFn,?_,?_⟩
  · intro n A nA
    have ar := (pow A).mp (cmpFn.output_mem_of_pairMember nA)
    exact ⟨ar,(theorem32_exact C real ar).mpr ((treeBaire_iff C real).mpr (readCmp n A nA).1)⟩
  · intro i A d x y v h a b iA dr xb yb split xv yh ia ib
    have dec : SplitDecode w f g d x y := ⟨fn0_of_function_l K ((real.2 d).mp dr),
      realB x xb,realB y yb, (gh_fixed_split Z real digits dr (sub x xb) (sub y yb)).mpr split⟩
    have rank_from_vector n y a v (yv : Rd_entry_d y v V) (na : Rd_entry_d n a v) :
        NormValue Z w Λ Y F T n y a := by
      obtain ⟨q,qp,qa⟩ := (bundle y v yv n a).mp na
      obtain ⟨_,i,x,ip,nv⟩ := (readG q a).mp qa
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp ip
      exact nv
    exact ((readCmp i A iA).2 d x y dec).trans (norm_values_read Z real.1 oΛ
      (cmpFn.input_mem_of_pairMember iA) pair (rank_from_vector i x a v xv ia) (rank_from_vector i y b h yh ib))
#print axioms gh_source_certificate
end UltimateL.HODSeat.UBScaleSource
