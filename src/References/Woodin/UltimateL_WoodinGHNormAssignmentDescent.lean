import UltimateL_WoodinGHNormAssignmentRecover
import UltimateL_WoodinGHNormProperMicroDescent
import UltimateL_WoodinGHNormMicroPairSupport

/-! Construct the two assignment shelves *before* taking the actual
finite-fragment hull, carry them in one genuine microstep, and remove
successor-height assignment tears on its strictly earlier successor.
No shelf-correctness or countable-closure premise is imposed on the
new carrier. Extra finite objects and formulas remain free. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1700000

noncomputable def ghNormAssignmentShelfBlock : Formula 1 9 :=
  ghNormAssignmentShelf_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
theorem gh_norm_assignment_shelf_block_closed : ghNormAssignmentShelfBlock.FreeClosed :=
  ghNormAssignmentShelf_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem gh_norm_assignment_shelf_descent {w R f g S α V U FS Cap X : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ j, M.mem j α) (rs : M.mem R S)
    (su : M.mem S U) (αu : M.mem α U) (fsu : M.mem FS U) (fs : GhNormPartialNames (M:=M) R S FS)
    (cap : M.mem Cap U) (power : ∀ Y, M.mem Y Cap ↔ M.mem Y U ∧ M.MemberSubset Y R)
    (xu : M.mem X U) (extra : List M.Domain) (inside : ∀ z∈extra,M.mem z U) (Φ : Lr_family) :
    ∃ i M₀ A H G C F γ V' W T X',
      GhNormProperMicro Z w R S α V U i M₀ extra Φ A H G C F γ V' W T ∧
      Rd_entry_d X X' F ∧ M.mem X' T ∧ ∀ a b, Vr_d W a X' → M.SuccessorOf a b → M.mem w a →
        ∀ x, M.mem x W → M.IsSetFunctionFromTo J x w X' → M.mem x T := by
  have tv := ja_transitive_l S K₁ ss stage.2
  have tr := jh_step_transitive_l K₁ tv step
  have ru := tr S su R rs
  have fS := ss R rs f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gS := ss R rs g ((real.2 g).mpr (fn0_function_l K idx.snd))
  have ws : M.MemberSubset w S := by
    obtain ⟨r,rr⟩ := baire_nonempty_l J Z real
    intro k kw
    obtain ⟨_,_,p,kp,pr⟩ := ((real.2 r).mp rr).2.2 k kw
    exact (kp.mem_l M ss (ss r (ss R rs r rr) p pr)).1
  have rud := (jh_step_spec_l K₁ step).1
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨d,s,dw⟩ := real.1.1.2 o ow
  have ne : o ≠ d := fun e=>KP.mem_irrefl_d K o (e ▸ s.predecessor_mem)
  obtain ⟨P,L,D,pu,lu,du,shelf⟩ := gh_norm_assignment_shelf_exists Z tv step wu xu
    (tr S su f fS) (tr S su g gS) (tr w wu o ow) (tr w wu d dw)
  obtain ⟨B₀,W₀,Q,tower⟩ := gh_norm_jensen_micro_tower Z real.1 tv step
  let par := [w,X,P,L,D]
  have inU : ∀ z∈par,M.mem z U := by simp [par,wu,xu,pu,lu,du]
  obtain ⟨i,M₀,ix,contained⟩ := gh_norm_micro_at_finite Z real.1 tower (Cap::par)
    (fun z h=>(List.mem_cons.mp h).elim (fun e=>e.symm ▸ cap) (inU z))
  let qs := ghPureQueries ghNormAssignmentShelfBlock gh_norm_assignment_shelf_block_closed
  obtain ⟨A,H,G,C,F,γ,V',W,T,m⟩ := gh_norm_native_micro_descent Z real idx ss stage step nz rs su αu fsu fs cap power
    tower ix (contained Cap List.mem_cons_self) (par++extra) (fun z h=>(List.mem_append.mp h).elim (inU z) (inside z)) (qs++Φ)
  have image z (h : z∈par) := m.collapse.copy.function.2.1 z
    (m.fragment.keep z (List.mem_append_left _ h))
  obtain ⟨X',_,xx⟩ := image X (by simp [par])
  obtain ⟨P',_,pp⟩ := image P (by simp [par])
  obtain ⟨L',_,ll⟩ := image L (by simp [par])
  obtain ⟨D',_,dd⟩ := image D (by simp [par])
  have ww := m.collapse.subsets w (m.fragment.keep w (List.mem_append_left _ (by simp [par]))) ws
  have inT z y (h : z∈par) (edge : Rd_entry_d z y F) : M.mem y T :=
    (m.collapse.copy.member z M₀ y T edge m.micro_image).mp (contained z (List.mem_cons_of_mem _ h))
  let oldArgs := fun j : Fin 9=>[w,X,f,g,o,d,P,L,D].get j
  let newArgs := fun j : Fin 9=>[w,X',f,g,o,d,P',L',D'].get j
  have read (v : Fin 9→M.Domain) : Formula.satisfies ⟨v,fun _=>S⟩ ghNormAssignmentShelfBlock ↔
      GhNormAssignmentShelf (M:=M) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
    unfold ghNormAssignmentShelfBlock
    exact ghNormAssignmentShelf_sat_l Z.1 _ _ _ _ _ _ _ _ _ _
  have link : ∀j,Rd_entry_d (oldArgs j) (newArgs j) F :=
    Fin.cases ww (Fin.cases xx (Fin.cases (m.collapse.fixes f fS) (Fin.cases (m.collapse.fixes g gS)
      (Fin.cases (m.collapse.fixes o (ws o ow)) (Fin.cases (m.collapse.fixes d (ws d dw))
        (Fin.cases pp (Fin.cases ll (Fin.cases dd (fun j=>j.elim0)))))))))
  have shelves := (read newArgs).mp ((m.fragment.transfer Z m.transitive m.collapse ghNormAssignmentShelfBlock
    gh_norm_assignment_shelf_block_closed (gh_norm_assignment_shelf_delta ..) (fun q h=>List.mem_append_left Φ h)
    oldArgs newArgs link).mp ((read oldArgs).mpr shelf))
  have simple : GhNormProperMicro Z w R S α V U i M₀ extra Φ A H G C F γ V' W T :=
    {m with fragment := m.fragment.forget Z (fun _ h=>List.mem_append_right _ h) (fun _ h=>List.mem_append_right _ h)}
  have xt := inT X X' (by simp [par]) xx
  refine ⟨i,M₀,A,H,G,C,F,γ,V',W,T,X',simple,xx,xt,?_⟩
  obtain ⟨_,_,_,tower',raw⟩ := m.micro
  obtain ⟨tw,tt⟩ := tower'.inside i T raw
  have tv' := ja_transitive_l S K₁ ss m.stage.2
  have sub := jh_step_transitive_l K₁ tv' m.successor T tw
  have keep := (jh_step_spec_l K₁ m.successor).2.1
  intro a b rank suc wa x xw fn
  exact gh_norm_successor_assignment_recover Z real.1 idx ow dw ne tv' m.successor tt sub
    (sub w (inT w w (by simp [par]) ww)) xt (keep f (ja_seed_l S K₁ m.stage.2 f fS))
    (keep g (ja_seed_l S K₁ m.stage.2 g gS)) (inT P P' (by simp [par]) pp) (inT L L' (by simp [par]) ll)
    (inT D D' (by simp [par]) dd) shelves rank suc wa xw fn

#print axioms gh_norm_assignment_shelf_block_closed
#print axioms gh_norm_assignment_shelf_descent
end UltimateL.Intro.RankMarker
