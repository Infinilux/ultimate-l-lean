import ColumnVpTape
import UltimateL_WoodinHCGuardTrack
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def VpSupport (q : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ reads : List (M.Domain × M.Domain),
    (∀ r ∈ reads,Rd_entry_d r.1 r.2 q) ∧
    ∀ s,(∀ r ∈ reads,Rd_entry_d r.1 r.2 s) → P s

theorem vp_support_map {q : M.Domain} {P Q : M.Domain → Prop}
    (h : VpSupport q P) (f : ∀ s,P s → Q s) : VpSupport q Q := by
  obtain ⟨l,lr,h⟩ := h
  exact ⟨l,lr,fun s sr=>f s (h s sr)⟩

theorem vp_support_pair {q : M.Domain} {P Q : M.Domain → Prop}
    (h : VpSupport q P) (g : VpSupport q Q) : VpSupport q (fun s=>P s ∧ Q s) := by
  obtain ⟨l,lr,h⟩ := h
  obtain ⟨r,rr,g⟩ := g
  exact ⟨l++r,fun a ha=>(List.mem_append.mp ha).elim (lr a) (rr a),
    fun s sr=>⟨h s (fun a ha=>sr a (List.mem_append.mpr (.inl ha))),
      g s (fun a ha=>sr a (List.mem_append.mpr (.inr ha)))⟩⟩

theorem vp_support_row {q i n p b s : M.Domain} (h : VpRow (M:=M) q i n p b s) :
    VpSupport q (fun t=>VpRow (M:=M) t i n p b s) := by
  obtain ⟨a,c,d,ia,anc,cpd,dbs⟩ := h
  refine ⟨List.cons (i,a) List.nil,?_,?_⟩
  · intro r hr
    have eq : r=(i,a) := List.mem_singleton.mp hr
    exact eq.symm ▸ ia
  · intro t tr
    exact ⟨a,c,d,tr (i,a) (.head _),anc,cpd,dbs⟩

theorem vp_support_real {q i n : M.Domain} (h : VpTapeReal (M:=M) q i n) :
    VpSupport q (fun t=>VpTapeReal (M:=M) t i n) := by
  obtain ⟨p,b,s,row⟩ := h
  exact vp_support_map (vp_support_row row) fun _ h=>⟨p,b,s,h⟩

theorem vp_support_play {q i p : M.Domain} (h : VpTapePlay (M:=M) q i p) :
    VpSupport q (fun t=>VpTapePlay (M:=M) t i p) := by
  obtain ⟨n,b,s,row⟩ := h
  exact vp_support_map (vp_support_row row) fun _ h=>⟨n,b,s,h⟩

theorem vp_support_enum {q i b : M.Domain} (h : VpTapeEnum (M:=M) q i b) :
    VpSupport q (fun t=>VpTapeEnum (M:=M) t i b) := by
  obtain ⟨n,p,s,row⟩ := h
  exact vp_support_map (vp_support_row row) fun _ h=>⟨n,p,s,h⟩

theorem vp_support_select {q i s : M.Domain} (h : VpTapeSelect (M:=M) q i s) :
    VpSupport q (fun t=>VpTapeSelect (M:=M) t i s) := by
  obtain ⟨n,p,b,row⟩ := h
  exact vp_support_map (vp_support_row row) fun _ h=>⟨n,p,b,h⟩

theorem vp_support_filter {q i p : M.Domain} (h : VpTapeH (M:=M) q i p) :
    VpSupport q (fun t=>VpTapeH (M:=M) t i p) := by
  obtain ⟨j,ij,jp⟩ := h
  exact vp_support_map (vp_support_pair (vp_support_enum ij) (vp_support_play jp)) fun _ h=>⟨j,h.1,h.2⟩

theorem vp_support_mono {q r : M.Domain} {P : M.Domain → Prop}
    (h : VpSupport q P) (sub : M.MemberSubset q r) : P r := by
  obtain ⟨l,lr,h⟩ := h
  exact h r fun v hv=>by
    obtain ⟨a,pa,aq⟩ := lr v hv
    exact ⟨a,pa,sub a aq⟩

include Z in
theorem vp_support_branch {w D F T q : M.Domain} {P : M.Domain → Prop}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w D F) (qf : M.IsSetFunctionFromTo J q w D)
    (branch : Branch_d F T q) (h : VpSupport q P) :
    ∃ s,M.mem s T ∧ P s := by
  obtain ⟨l,lr,h⟩ := h
  obtain ⟨s,st,sub,read⟩ := branch_prefix_contains_reads Z hw fs qf branch l lr
  exact ⟨s,st,h s read⟩

#print axioms vp_support_branch
end UltimateL.RouteCol
