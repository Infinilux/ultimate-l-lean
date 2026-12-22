import UltimateL_WoodinGHRootSyntax

/-! One finite HC sentence suffices to recognize a marked graph.
The only predicate is the real-set code. The graph and its collapse
are reconstructed internally and need no parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Arguments are x, ω, f and g in that order. -/
noncomputable def ghTraceHC (φ : Formula 1 2) (cl : φ.FreeClosed) : Kh_form_m 4 :=
  .conj (kh_rename_m (.conj ghChainHC (.conj ghMarkHC ghCoverHC)) Fin.succ)
    (ghRootTestHC φ cl)

set_option maxHeartbeats 1000000 in
theorem gh_trace_hc_read (p : GhNameQueryData Z) (ct : p.HC = Kh_counted_d p.ω)
    (idx : Kc_index_d J p.ω p.f p.g) (sub : M.MemberSubset p.E p.R)
    {x : M.Domain} (xr : M.mem x p.R) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Kh_truth_d p.E p.HC (ghTraceHC φ cl) (fun i => [x,p.ω,p.f,p.g].get i) ↔
      GhGraphTest Z p.ω p.R p.f p.g x p.E p.P φ ∧ GhMarked Z p.ω p.R p.f p.g p.P := by
  let v : Fin 3 → M.Domain := fun i => [p.ω,p.f,p.g].get i
  let u : Fin 4 → M.Domain := fun i => [x,p.ω,p.f,p.g].get i
  have eq : u ∘ Fin.succ = v := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have eq' : u = Fin.cases x v := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  have first : Kh_truth_d p.E p.HC (kh_rename_m (.conj ghChainHC (.conj ghMarkHC ghCoverHC))
      Fin.succ) u ↔ GhNoRealChain (M := M) p.ω p.f p.g p.R p.P ∧ GhMarked Z p.ω p.R p.f p.g p.P ∧
      ∀ y, M.mem y p.R → ∃ a, M.mem a p.R ∧ GhRealRow Z p.ω p.R p.P a y := by
    rw [kh_rename_truth_l,eq]
    exact and_congr (gh_chain_hc_truth Z p) (and_congr (gh_mark_hc_truth Z p ct idx)
      (gh_cover_hc_truth Z p ct idx))
  have second := (Iff.of_eq (congrArg (Kh_truth_d p.E p.HC (ghRootTestHC φ cl)) eq')).trans
    (gh_root_test_hc_truth Z p ct idx (p.cover _ xr) φ cl)
  constructor
  · rintro ⟨left,right⟩
    obtain ⟨chain,mark,rows⟩ := first.mp left
    obtain ⟨cg,seed⟩ := second.mp right
    exact ⟨⟨sub,p.read,chain,cg,rows,p.hne,seed⟩,mark⟩
  · rintro ⟨⟨_,_,chain,cg,rows,_,seed⟩,mark⟩
    exact ⟨first.mpr ⟨chain,mark,rows⟩,second.mpr ⟨cg,seed⟩⟩

theorem gh_trace_hc_truth {ω R x f g E : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g)
    (xr : M.mem x R) (sub : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Kh_truth_d E (Kh_counted_d ω) (ghTraceHC φ cl) (fun i => [x,ω,f,g].get i) ↔
      GhTraceGraph Z ω R f g x E φ := by
  constructor
  · intro h
    obtain ⟨P,_,read⟩ := hc_name_edges Z (ω := ω) (R := R) (f := f) (g := g) (E := E)
    exact ⟨P,(gh_trace_hc_read Z (ghCountedQuery Z real idx read) rfl idx sub xr φ cl).mp h⟩
  · rintro ⟨P,test,mark⟩
    exact (gh_trace_hc_read Z (ghCountedQuery Z real idx test.2.1) rfl idx sub xr φ cl).mpr
      ⟨test,mark⟩

attribute [irreducible] ghTraceHC
#print axioms gh_trace_hc_read
#print axioms gh_trace_hc_truth
end UltimateL.Intro.RankMarker
