import UltimateL_WoodinOrdinaryLevyHomogeneous
import UltimateL_WoodinClosureReduction
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence

/-! # A single suitable ordinary generic per countable ground suffices

This works for the actual parameter-free trace sentence, not an assertion
that individual set witnesses or parameterized queries are invariant under
changing the generic. Ordinary presentations may even use different raw
order sets, provided their entries agree on the actual carrier. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro OrdinaryMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem ordinary_ground_decision {w δ K P R : M.Domain} (l : Levy Z w δ K P R)
    (hw : M.IsOmega w) (oδ : M.IsOrdinal δ) {G : M.Domain → Prop}
    (g : Generic_d M P R P G) (φ : Sentence) :
    (extension_l M Z P R P G).SatisfiesSentence φ ↔ Gforce_d M P R P φ.formula Fin.elim0 := by
  let O := Levy.poset Z l
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨e,ck,_,_⟩ := check_map_l O Z g hp
  let η : Env (extension_l M Z P R P G) 0 := ⟨Fin.elim0, fun _ => e w⟩
  exact ((sat_at φ (fun _ => e w)).symm).trans
    (whom_ground_truth_l O Z g hp e ck (l.weaklyHomogeneous Z hw oδ)
       φ.formula φ.freeClosed Fin.elim0 η (fun i => i.elim0)).symm

private theorem presentation_congr {B R S : M.Domain} {G : M.Domain → Prop}
    (rel : ∀ p q, M.mem p B → M.mem q B → (Entry_d M p q R ↔ Entry_d M p q S))
    (φ : Sentence) :
    (extension_l M Z B R B G).SatisfiesSentence φ ↔ (extension_l M Z B S B G).SatisfiesSentence φ := by
  obtain ⟨f,mem,_,onto,_⟩ := extension_order_congr_l (G:=G) (z:=B) Z rel
  obtain ⟨x⟩ := (extension_l M Z B R B G).nonempty
  let α : Env (extension_l M Z B R B G) 0 := ⟨Fin.elim0, fun _ => x⟩
  have closed := Formula.closed_env_l φ.formula φ.freeClosed (ρ := image_env_l f α)
    (η := ⟨Fin.elim0,fun _ => f x⟩) (funext (fun i => i.elim0))
  exact (sat_at φ (fun _ => x)).symm.trans
    ((formula_image_l f onto mem φ.formula α).trans (closed.trans (sat_at φ (fun _ => f x))))

/-- Every closed membership sentence has the same truth value in any
two genuine <δ Lévy generic extensions of this countable context. -/
theorem ordinary_collapse_sentence_invariant (c : Sealing.Context.{u}) (H J : Collapse c) (φ : Sentence) :
    (Collapse.extension c H).SatisfiesSentence φ ↔ (Collapse.extension c J).SatisfiesSentence φ := by
  let Z₀ := ZFC.models_zf_l c.C
  obtain ⟨_,_,card,_⟩ := c.sc.1
  rcases H with ⟨K,P,R,l,G,g⟩
  rcases J with ⟨K',P',R',l',G',g'⟩
  have pos := Z₀.1.eq_of_same_members K K' (fun s => (l.positions s).trans (l'.positions s).symm)
  subst K'
  have pool := Z₀.1.eq_of_same_members P P' (fun s => (l.conditions s).trans (l'.conditions s).symm)
  subst P'
  have rows (p q : c.M.Domain) (_ : c.M.mem p P) (_ : c.M.mem q P) :
      Entry_d c.M p q R ↔ Entry_d c.M p q R' := (l.order p q).trans (l'.order p q).symm
  have other : Generic_d c.M P R P G' := (generic_order_l rows G').mpr g'
  exact (ordinary_ground_decision Z₀ l c.omega card.1 g φ).trans
    ((ordinary_ground_decision Z₀ l c.omega card.1 other φ).symm.trans (presentation_congr Z₀ rows φ))

/-- For this context the target is equivalent to one good ordinary
collapse extension. The existing existential construction supplies the
generic in the forward implication; homogeneity proves the reverse. -/
theorem test_iff_one_ordinary_trace (c : Sealing.Context.{u}) :
    Test c ↔ ∃ H : Collapse c, (Collapse.extension c H).SatisfiesSentence traceSentence := by
  rw [test_iff]
  constructor
  · intro all
    obtain ⟨H⟩ := collapse_exists (c:=c)
    exact ⟨H,all H⟩
  · rintro ⟨H,yes⟩ J
    exact (ordinary_collapse_sentence_invariant c H J traceSentence).mp yes

/-- It suffices to produce all actual query birth witnesses in one
chosen ordinary collapse for each ground, using just one actual checked
embedding and the unique canonical real/Γ/seed parameters there. -/
def OneOrdinaryQueryTest (c : Sealing.Context.{u}) : Prop :=
  ∃ H : Collapse c, ∃ e : FullMap c.M (Collapse.extension c H),
    (∀ a, Gval_d c.M H.P H.U H.P H.H a (e.map a)) ∧
    ∃ R Γ : (Collapse.extension c H).Domain,
      Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c H))) (e.map c.w) R ∧
      TopGamma (M:=Collapse.extension c H) (e.map c.w) R Γ ∧
      ∃ S : (Collapse.extension c H).Domain, ∃ s : Seed (M:=Collapse.extension c H) Γ R S,
        AllOutputs (Collapse.zf c H) s (HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=e))

theorem test_iff_one_ordinary_query (c : Sealing.Context.{u}) : Test c ↔ OneOrdinaryQueryTest c := by
  constructor
  · intro t
    obtain ⟨H⟩ := collapse_exists (c:=c)
    let O := Levy.poset (ZFC.models_zf_l c.C) H.levy
    obtain ⟨p,hp⟩ := H.generic.inhabited
    obtain ⟨j,ck,jf,ji⟩ := check_map_l O (ZFC.models_zf_l c.C) H.generic hp
    let e : FullMap c.M (Collapse.extension c H) := ⟨j,ji,jf⟩
    have ge a : Gval_d c.M H.P H.U H.P H.H a (e.map a) :=
      (gval_check_map_l O (ZFC.models_zf_l c.C) H.generic hp j ck a (j a)).mpr rfl
    obtain ⟨w,R,Γ,ba,ga⟩ := topGround (Collapse.zf c H)
    have eq := KP.kp_omega_image_eq_l (ZF.modelsKP (ZFC.models_zf_l c.C)) (ZF.modelsKP (Collapse.zf c H))
      e.map e.inj e.full c.omega ba.1
    subst w
    obtain ⟨S,s⟩ := seed_exists (Collapse.zf c H) Γ R
    exact ⟨H,e,ge,R,Γ,ba,ga,S,s,((test_iff_hom_star_outputs c (actual_hom_star_comparison c)).mp t)
      H e ge R Γ ba ga S s⟩
  · rintro ⟨H,e,ge,R,Γ,ba,ga,S,s,wit⟩
    apply (test_iff_one_ordinary_trace c).mpr
    refine ⟨H,(trace_iff (Collapse.zf c H) ba ga).mpr ?_⟩
    exact (trace_iff_outputs_of_represented_class (Collapse.zf c H) ba ga s _
      (actual_hom_star_comparison c H e ge R Γ ba ga)).mpr wit

theorem woodin49_iff_one_ordinary_query :
    Derives ZFC weakSentence ↔ ∀ c : Sealing.Context.{0}, OneOrdinaryQueryTest c :=
  weak_iff_derives.symm.trans ⟨fun f c => (test_iff_one_ordinary_query c).mp (f c),
    fun f c => (test_iff_one_ordinary_query c).mpr (f c)⟩

#print axioms ordinary_collapse_sentence_invariant
#print axioms test_iff_one_ordinary_trace
#print axioms woodin49_iff_one_ordinary_query
end UltimateL.Intro.WeakCollapse
