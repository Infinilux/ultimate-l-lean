import ColumnZhuCapturedHeightCut

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2600000
include Z

/-- The genuine finite prefix only reads height entries in its actual
index, so the truncated table can be used without changing ANY prior
condition or order edge. -/
theorem zhu_fp_at_agree {w A B n p : M.Domain}
    (eq : ∀ i α,M.mem i n→(Rd_entry_d i α A↔Rd_entry_d i α B)) :
    Fp_at_d I w A n p↔Fp_at_d I w B n p := by
  constructor
  · intro h
    refine ⟨h.function,h.domain,?_⟩
    intro i s is
    obtain ⟨α,j,ia,jw,ff⟩ := h.coordinates i s is
    exact ⟨α,j,(eq i α ((h.domain i).mpr ⟨s,is⟩)).mp ia,jw,ff⟩
  · intro h
    refine ⟨h.function,h.domain,?_⟩
    intro i s is
    obtain ⟨α,j,ia,jw,ff⟩ := h.coordinates i s is
    exact ⟨α,j,(eq i α ((h.domain i).mpr ⟨s,is⟩)).mpr ia,jw,ff⟩

theorem zhu_fp_stage_agree {w A B n C S b : M.Domain}
    (eq : ∀ i α,M.mem i n→(Rd_entry_d i α A↔Rd_entry_d i α B))
    (s : Fp_stage_d Z w A n C S b) : Fp_stage_d Z w B n C S b :=
  ⟨⟨fun p=>(s.stage.conditions p).trans (zhu_fp_at_agree Z eq),s.stage.order⟩,s.relation,s.member,s.top⟩

/-- The literal cut height graph is equal to the original height
entries on every required prefix. This uses actual functionality
and an original ordinal bound, not just pointwise membership of the
cut's visible initial values. -/
theorem zhu_height_cut_agree {w η l κ U A n L : M.Domain}
    (cut : ZhuHeightCut w η l κ U A)
    (_fn : M.IsSetFunctionFromTo I η w L)
    (nw : M.MemberSubset n w) (nl : M.MemberSubset n l)
    (bound : ∀ i α,M.mem i n→Rd_entry_d i α η→M.mem α U) :
    ∀ i α,M.mem i n→(Rd_entry_d i α A↔Rd_entry_d i α η) := by
  intro i α hi
  constructor
  · intro ia
    obtain h|h := (cut.2.2 i (nw i hi) α (cut.1.bound_l ia).2).mp ia
    · exact h.2
    · exact (h.1 (nl i hi)).elim
  · intro ia
    exact (cut.2.2 i (nw i hi) α (bound i α hi ia)).mpr (.inl ⟨nl i hi,ia⟩)

#print axioms zhu_fp_at_agree
#print axioms zhu_fp_stage_agree
#print axioms zhu_height_cut_agree
end UltimateL.RouteCol
