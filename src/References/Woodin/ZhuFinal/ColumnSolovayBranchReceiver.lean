import ColumnSolovayAnchoredChoice
import UltimateL_WoodinHCGuardTrack
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A completed ranked diagram on names in any actual set D is enough
to recover the original selected chart. Its literal rows are calibrated
using the already verified countable charts. The R-row is exhausted by
literal old reals, not by every real of some new outer universe. -/
structure CompletedRows (w D P R x f g p z : M.Domain) (hne : ∃ a,M.mem a D)
    (ψ : Rt_form_m 3) (sign : Bool) : Prop where
  rank : ∃ α F, M.IsOrdinal α ∧ M.IsSetFunctionFromTo J F D α ∧
    ∀ a b u v, Rd_entry_d a b P → Rd_entry_d a u F → Rd_entry_d b v F → M.mem u v
  congr : ∀ a b, M.mem a D → M.mem b D → GhPredEq D P a b →
    ∀ c, M.mem c D → Rd_entry_d a c P → Rd_entry_d b c P
  relation : M.IsSetRelationOn J P D
  labels : ∃ η : Env (smdl_structure_l J (R:=P) hne) 8,
    Formula.satisfies η (extra ψ sign) ∧
    (∀ i : Fin 5, GhRealRow Z w D P (η.bound (litName i)).val ([x,f,g,p,z].get i)) ∧
    (∀ a, M.mem a D → Rd_entry_d a (η.bound 2).val P →
      ∃ r, M.mem r R ∧ GhRealRow Z w D P a r) ∧
    (∀ r, M.mem r R → ∃ a, M.mem a D ∧ Rd_entry_d a (η.bound 2).val P ∧ GhRealRow Z w D P a r)

set_option maxHeartbeats 1000000 in
include Z in
theorem completed_rows_collapse {w D P R x f g p z : M.Domain} (hne : ∃ a,M.mem a D)
    (ψ : Rt_form_m 3) (sign : Bool) (rows : CompletedRows Z w D P R x f g p z hne ψ sign) :
    ∃ T, M.TransitiveSet T ∧ AnchoredExtra R T x f g p z ψ sign := by
  obtain ⟨α,L,oa,lf,less⟩ := rows.rank
  obtain ⟨Q,well,edge⟩ := wf_membership_l Z α
  have wf' := wf_of_map_l Z well (fn0_of_function_l K lf)
    (fun a b u v ab au bv=>(edge u v).mpr ⟨lf.output_mem_of_pairMember au,lf.output_mem_of_pairMember bv,less a b u v ab au bv⟩)
  obtain ⟨T,F,wf⟩ := wc_map_exists_l Z wf'
  obtain ⟨η,test,lit,forward,back⟩ := rows.labels
  obtain ⟨v,vT,_⟩ := wf.function.2.1 hne.choose hne.choose_spec
  let ny : Nonempty {u // M.mem u T} := ⟨⟨v,vT⟩⟩
  obtain ⟨j,jval,jonto,truth⟩ := collapse_formula Z hne wf rows.congr ny
  have val (i : Fin 5) : (j (η.bound (litName i))).val=[x,f,g,p,z].get i :=
    (fn0_function_l K wf.function).1.2 _ _ _ (jval (η.bound (litName i))) (gh_real_row_value Z wf rows.congr (lit i))
  have rr : (j (η.bound 2)).val=R := Z.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro hit
      have rT := (wf.function.bound_l (jval (η.bound 2))).2
      obtain ⟨a,aD,ay⟩ := wf.onto y (wf.transitive _ rT y hit)
      have old := (wf.member_l Z rows.congr ay (jval (η.bound 2))).mpr hit
      obtain ⟨r,rR,row⟩ := forward a aD old
      have eq := (fn0_function_l K wf.function).1.2 _ _ _ (gh_real_row_value Z wf rows.congr row) ay
      exact eq ▸ rR
    · intro yr
      obtain ⟨a,_,ar,row⟩ := back y yr
      exact (wf.member_l Z rows.congr (gh_real_row_value Z wf rows.congr row) (jval (η.bound 2))).mp ar
  exact ⟨T,wf.transitive,ny,image_env_l j η,(truth (extra ψ sign) η).mp test,rr,val⟩

#print axioms completed_rows_collapse
end EmptyBasis
end UltimateL.Intro.RankMarker
