import UltimateL_WoodinGHMarkSyntax

/-! The real cover and the seed, congruence and definition tests use
only three coding parameters and the distinguished real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

noncomputable def ghRawAtHC (ψ : Formula 1 1) (cl : ψ.FreeClosed) : Kh_form_m 5 :=
  hc_raw_formula hc_name_guard hc_name_edge ψ cl (fun i => [2,3,4].get i) (fun _ => 0)

/-- Free variables are x, ω, f, g. -/
noncomputable def ghRootedRowHC (φ : Kh_form_m 5) : Kh_form_m 4 :=
  .existsE (.conj (kh_rename_m ghRealRowHC (fun i => [2,3,4,0,1].get i)) φ)

noncomputable def ghCoverHC : Kh_form_m 3 :=
  .neg (.existsE (.conj hc_name_guard (.neg (ghRootedRowHC (.equal 0 0)))))

noncomputable def ghRootTestHC (φ : Formula 1 2) (cl : φ.FreeClosed) : Kh_form_m 4 :=
  ghRootedRowHC (.conj (ghRawAtHC gh_raw_congr_m gh_raw_congr_closed)
    (.conj (ghRawAtHC (ghSomeSeed_m .newest) (ghSomeSeed_m_freeClosed _ rfl))
      (ghRawAtHC (gh_raw_od_m φ) (gh_raw_od_closed φ cl))))

variable (p : GhNameQueryData Z)
    (ct : p.HC = Kh_counted_d p.ω) (idx : Kc_index_d J p.ω p.f p.g)

private def ghRootArgs (x : M.Domain) : Fin 4 → M.Domain :=
  Fin.cases x (fun i => [p.ω,p.f,p.g].get i)

theorem gh_raw_at_hc_truth (ψ : Formula 1 1) (cl : ψ.FreeClosed) (x : M.Domain)
    (a : p.raw.Domain) :
    Kh_truth_d p.E p.HC (ghRawAtHC ψ cl) (Fin.cases a.val (ghRootArgs Z p x)) ↔
      Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) ψ := by
  let u : Fin 5 → M.Domain := Fin.cases a.val (ghRootArgs Z p x)
  unfold ghRawAtHC
  exact hc_name_query_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read p.hne (m := 5) ψ cl
    (fun i => [2,3,4].get i) (fun _ => 0) u
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (fun _ => rfl)

include ct idx
private theorem gh_rooted_row_truth (ψ : Kh_form_m 5) {x : M.Domain} (xh : p.HC x) :
    Kh_truth_d p.E p.HC (ghRootedRowHC ψ) (ghRootArgs Z p x) ↔
      ∃ a : p.raw.Domain, GhRealRow Z p.ω p.R p.P a.val x ∧
        Kh_truth_d p.E p.HC ψ (Fin.cases a.val (ghRootArgs Z p x)) := by
  have row (u) (uh : p.HC u) :
      Kh_truth_d p.E p.HC (kh_rename_m ghRealRowHC (fun i => [2,3,4,0,1].get i))
        (Fin.cases u (ghRootArgs Z p x)) ↔ GhRealRow Z p.ω p.R p.P u x := by
    have eq : (Fin.cases u (ghRootArgs Z p x)) ∘ (fun i : Fin 5 => [2,3,4,0,1].get i) =
        fun i => [p.ω,p.f,p.g,u,x].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    rw [kh_rename_truth_l,eq]
    exact gh_real_row_hc_truth Z p ct idx uh xh
  constructor
  · rintro ⟨u,uh,hit,test⟩
    obtain ⟨T,h,C,i,tr,sm,m,ix,iu⟩ := (row u uh).mp hit
    exact ⟨⟨u,m.names.output_mem_of_pairMember iu⟩,⟨T,h,C,i,tr,sm,m,ix,iu⟩,test⟩
  · rintro ⟨a,hit,test⟩
    have ah := p.cover a.val a.property
    exact ⟨a.val,ah,(row a.val ah).mpr hit,test⟩

theorem gh_cover_hc_truth :
    Kh_truth_d p.E p.HC ghCoverHC (fun i => [p.ω,p.f,p.g].get i) ↔
      ∀ y, M.mem y p.R → ∃ a, M.mem a p.R ∧ GhRealRow Z p.ω p.R p.P a y := by
  have guard (x) (xh : p.HC x) :
      Kh_truth_d p.E p.HC hc_name_guard (ghRootArgs Z p x) ↔ M.mem x p.R := by
    have eq : ghRootArgs Z p x = fun i => [x,p.ω,p.f,p.g].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    exact (Iff.of_eq (congrArg (Kh_truth_d p.E p.HC hc_name_guard) eq)).trans
      (hc_name_guard_truth Z p.trans p.real p.wH p.fH p.gH x xh)
  constructor
  · intro h y yr
    have yh := p.cover y yr
    have yes := Classical.byContradiction (p := Kh_truth_d p.E p.HC
      (ghRootedRowHC (.equal 0 0)) (ghRootArgs Z p y)) (fun no => h ⟨y,yh,(guard y yh).mpr yr,no⟩)
    obtain ⟨a,hit,_⟩ := (gh_rooted_row_truth Z p ct idx _ yh).mp yes
    exact ⟨a.val,a.property,hit⟩
  · intro h
    rintro ⟨y,yh,pass,miss⟩
    obtain ⟨a,ar,hit⟩ := h y ((guard y yh).mp pass)
    exact miss ((gh_rooted_row_truth Z p ct idx (.equal 0 0) yh).mpr ⟨⟨a,ar⟩,hit,rfl⟩)

set_option maxHeartbeats 1000000 in
theorem gh_root_test_hc_truth {x : M.Domain} (xh : p.HC x) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Kh_truth_d p.E p.HC (ghRootTestHC φ cl) (Fin.cases x (fun i => [p.ω,p.f,p.g].get i)) ↔
      (∀ a b, M.mem a p.R → M.mem b p.R → GhPredEq p.R p.P a b →
        ∀ u, M.mem u p.R → Rd_entry_d a u p.P → Rd_entry_d b u p.P) ∧
      ∃ a : p.raw.Domain, GhRealRow Z p.ω p.R p.P a.val x ∧
        Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (ghSomeSeed_m .newest) ∧
        Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (gh_raw_od_m φ) := by
  unfold ghRootTestHC
  refine (gh_rooted_row_truth Z p ct idx _ xh).trans ?_
  have cg := fun a => (gh_raw_at_hc_truth Z p gh_raw_congr_m gh_raw_congr_closed x a).trans
    (gh_raw_congr_read a)
  have seed := gh_raw_at_hc_truth Z p (ghSomeSeed_m .newest) (ghSomeSeed_m_freeClosed _ rfl) x
  have od := gh_raw_at_hc_truth Z p (gh_raw_od_m φ) (gh_raw_od_closed φ cl) x
  constructor
  · rintro ⟨a,row,congr,st,defn⟩
    refine ⟨?_,a,row,(seed a).mp st,(od a).mp defn⟩
    intro b c br cr eq u ur
    exact (cg a).mp congr ⟨b,br⟩ ⟨c,cr⟩ (fun t => eq t.val t.property) ⟨u,ur⟩
  · rintro ⟨congr,a,row,st,defn⟩
    refine ⟨a,row,(cg a).mpr ?_,(seed a).mpr st,(od a).mpr defn⟩
    exact fun b c eq u => congr b.val c.val b.property c.property
      (fun t tr => eq ⟨t,tr⟩) u.val u.property

attribute [irreducible] ghCoverHC ghRootTestHC
#print axioms gh_cover_hc_truth
#print axioms gh_root_test_hc_truth
end UltimateL.Intro.RankMarker
