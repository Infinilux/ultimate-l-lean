import UltimateL_Woodin44ODPairForcing
import UltimateL_Woodin44ODDigitNames

/-! The actual nonhomogeneous condition in Chan–Jackson Case II.
This condition is OD in p alone in the local L[p,d]; the outside
equivalence relation Q was not inserted as a local parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable (ψ : BinarySchema 1)
set_predicate GhCjGoodPart / ghCjGoodPart_m (p w X B) in N using ψ,W,W.1,I :=
  ⟪Ob_d(p,B) ∧ B ⊆ X ∧ ∀ b ∈ B, ∀ c ∈ B, GhCjPairQuery(p,w,b,c)⟫
set_predicate GhCjBadPool / ghCjBadPool_m (p w X U) in N using ψ,W,W.1,I :=
  ⟪∀ a, a ∈ U ↔ a ∈ X ∧ ¬ ∃ B, a ∈ B ∧ GhCjGoodPart(p,w,X,B)⟫

include W in
theorem gh_cj_local_uncovered {p w X : N.Domain} (real : Baire_d I w X) :
    ∃ U, Ob_d p U ∧ GhCjBadPool W ψ p w X U := by
  obtainₛ U,un := ⟪a ∈ X | ¬ ∃ B, a ∈ B ∧ GhCjGoodPart[ψ] (p,w,X,B)⟫ using I
  have ou : Ob_d p U := by
    let σ : UnarySchema 3 := ⟨closedₛ ghCjBadPool_m ψ (.bound 1) (.bound 2) (.bound 3) .newest⟩
    let ρ : Env N 3 := ⟨fun i => [p,w,X].get i,fun _ => p⟩
    apply ob_closed_l W p σ ρ (Fin.cases (ob_parameter_l W p) (Fin.cases (ob_ordinal_l W p (real.1.isOrdinal (ZF.modelsKP W)))
      (Fin.cases (ob_of_od_l W p (gh_baire_od W real)) (fun i => i.elim0))))
    intro Y
    have sat : σ.denote ρ Y ↔ GhCjBadPool W ψ p w X Y := by
      simp only [σ,schema_eval,ghCjBadPool_sat_l W]; rfl
    exact sat.trans ⟨fun h => W.1.eq_of_same_members Y U fun k => (h k).trans (un k).symm,
      fun eq => eq.symm ▸ un⟩
  exact ⟨U,ou,un⟩

include W Z
/-- Every local included OD condition has two actual Q-inequivalent
members. In particular Case II is not an assertion about a surrogate
internal equivalence relation of the local model. -/
theorem gh_cj_actual_bad_condition (e : FullMap N M)
    (ord : ∀ α, M.IsOrdinal α → ∃ v, e.map v=α)
    {w X p a : N.Domain} (loc : Baire_d I w X) {R Q : M.Domain}
    (amb : Baire_d J (e.map w) R) (ar : M.mem (e.map a) R)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (rep : GhCjRepresents Z (e.map w) R (e.map p) Q φ)
    (bad : ¬∃ B, Ob_d p B ∧ N.mem a B ∧ M.MemberSubset (e.map B) R ∧
       ∀ b c, M.mem b (e.map B) → M.mem c (e.map B) → Rd_entry_d b c Q)
    {I₀ : N.Domain} (codes : GhCjCodePool W p X I₀) :
    ∃ U u, Ob_d p U ∧ N.mem a U ∧ N.MemberSubset U X ∧ GhCjODMin W p U u ∧ N.mem u I₀ ∧
      ∀ i, N.mem i I₀ → GhCjStronger W p i u → ∀ V, GhCjODMin W p V i →
        ∃ y z, N.mem y V ∧ N.mem z V ∧ ¬ Rd_entry_d (e.map y) (e.map z) Q := by
  let ψ := ghCjReadSchema φ cl
  have realUp (z : N.Domain) : N.mem z X ↔ M.mem (e.map z) R := by
    rw [loc.2,amb.2]
    exact ⟨image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full,
      fun f => fn0_function_l (ZF.modelsKP W) ((rq_fn_image_l W Z e.map e.inj e.full w w z).mpr
      (fn0_of_function_l (ZF.modelsKP Z) f))⟩
  obtain ⟨U,ou,un⟩ := gh_cj_local_uncovered W ψ (p:=p) loc
  have au : N.mem a U := (un a).mpr ⟨(realUp a).mpr ar,by
    rintro ⟨B,ab,ob,sub,mono⟩
    apply bad
    refine ⟨B,ob,ab,?_,?_⟩
    · intro y yB
      obtain ⟨t,tB,rfl⟩ := (e.full B y).mp yB
      exact (realUp t).mp (sub t tB)
    · intro y z yB zB
      obtain ⟨s,sB,rfl⟩ := (e.full B y).mp yB
      obtain ⟨t,tB,rfl⟩ := (e.full B z).mp zB
      exact ((gh_cj_pair_read_exact W Z e loc amb ord cl rep).mp (mono s sB t tB)).2.2⟩
  have ux : N.MemberSubset U X := fun t tu => ((un t).mp tu).1
  obtain ⟨u,us⟩ := gh_cj_od_minimum W ou
  refine ⟨U,u,ou,au,ux,us,(codes u).mpr ⟨U,⟨ou,ux,a,au,au⟩,us⟩,?_⟩
  intro i ii iu V vi
  obtain ⟨V',vo,v'i⟩ := (codes i).mp ii
  have eq : V'=V := ob_eval_unique_l I W v'i.1 vi.1
  subst V'
  obtain ⟨B,C,bi,cu,inc⟩ := iu
  have eq₁ : B=V := ob_eval_unique_l I W bi.1 vi.1
  have eq₂ : C=U := ob_eval_unique_l I W cu.1 us.1
  subst B
  subst C
  obtain ⟨y,yV,_⟩ := vo.2.2
  apply Classical.byContradiction
  intro hn
  apply ((un y).mp (inc _ yV)).2
  refine ⟨V,yV,vo.1,vo.2.1,?_⟩
  intro b bV c cV
  exact (gh_cj_pair_read_exact W Z e loc amb ord cl rep).mpr
    ⟨(realUp b).mp (vo.2.1 _ bV),(realUp c).mp (vo.2.1 _ cV),Classical.byContradiction fun n => hn ⟨b,c,bV,cV,n⟩⟩

#print axioms gh_cj_local_uncovered
#print axioms gh_cj_actual_bad_condition
end UltimateL.Intro.RankMarker
