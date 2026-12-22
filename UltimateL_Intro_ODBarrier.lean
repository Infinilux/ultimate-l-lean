import UltimateL_Intro_Wellorder

/-!
# The ordinal definability obstruction

For *each fixed parameter* p of L(ℝ, Γ), a real fails to be OD[p]
there if the trace identity holds. The parameter can be the whole pair
(ℝ, Γ). We use the least ordinal code of an OD[p] representative in each
orbit, not a global choice function for arbitrary sets.
-/

namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {w R p : M.Domain}

/-- It is enough that *one* point in each orbit be definable from p
and ordinal parameters. -/
theorem color_of_definable (Z : M.Models ZF) (hw : M.IsOmega w) (d : M.Domain)
    (pick : ∀ r, M.mem r R → ∃ t, M.mem t R ∧ Orbit (M := M) w d r t ∧ Ob_d p t) :
    ∃ A, M.MemberSubset A R ∧ TailColor (M := M) w R d A := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ A, law := ⟪r ∈ R | ∃ S t, (∀ x, x ∈ S ↔ x ∈ R ∧ Orbit(w,d,r,x)) ∧
    Hb_pick_d(p,S,t) ∧ Same(w,d,r,t)⟫ using I
  have view {r S t} (hr : M.mem r R)
      (hs : ∀ x, M.mem x S ↔ M.mem x R ∧ Orbit (M := M) w d r x)
      (h : Hb_pick_d I p S t) :
      M.mem r A ↔ Same (M := M) w d r t := by
    refine (law r).trans ⟨?_, fun a => ⟨hr, S, t, hs, h, a⟩⟩
    rintro ⟨_, U, u, hu, hu', a⟩
    obtain rfl := Z.1.eq_of_same_members S U (fun x => (hs x).trans (hu x).symm)
    exact hb_pick_unique_l I Z hu' h ▸ a
  refine ⟨A, fun r hr => ((law r).mp hr).1, ?_⟩
  intro r hr s hs n hn flip
  have opp : Opp (M := M) w d r s := ⟨n, hn, flip⟩
  obtainₛ S, orbit := ⟪x ∈ R | Orbit(w,d,r,x)⟫
  have same (x) := (orbit x).trans (and_congr_right fun _ => Opp.orbit Z hw opp)
  obtain ⟨u, hu, ou, du⟩ := pick r hr
  obtain ⟨t, ht⟩ := hb_pick_exists_l I Z ⟨u, (orbit u).mpr ⟨hu, ou⟩, du⟩
  rw [view hr orbit ht, view hs same ht, Opp.same Z hw opp]
  exact ⟨fun h => Opp.not_same Z hw h, fun no => Or.resolve_left ((same t).mp ht.1).2 no⟩

theorem color_of_all_ob (Z : M.Models ZF) (hw : M.IsOmega w) (d : M.Domain)
    (all : ∀ x, M.mem x R → Ob_d p x) :
    ∃ A, M.MemberSubset A R ∧ TailColor (M := M) w R d A := by
  obtain ⟨e, _, he⟩ := hw.1.1
  exact color_of_definable Z hw d (fun x hx =>
    ⟨x, hx, Or.inl ⟨e, he, fun _ _ _ => Iff.rfl⟩, all _ hx⟩)

end UltimateL.Intro.Category

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Category
universe u
variable {M : Structure.{u}}

/-- The real may depend on p; interchanging those quantifiers would
make the statement false. -/
theorem trace_omits_parameter (CM : M.Models ZFC) {w R Γ S : M.Domain}
    (reals : Baire_d (pairs CM) w R) (good : TopGamma (M := M) w R Γ)
    (trace : Trace (M := M) R Γ) (seed : Seed (M := M) R Γ S)
    {r : (relativeModel (ZFC.models_zf_l CM) S).Domain}
    (eq : r.val = R) (p : (relativeModel (ZFC.models_zf_l CM) S).Domain) :
    ∃ x, (relativeModel (ZFC.models_zf_l CM) S).mem x r ∧ ¬Ob_d p x := by
  subst R
  let Z := ZFC.models_zf_l CM
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  have inner := la_inner_l Z seed.transitive
  apply Classical.byContradiction
  intro no
  have cover x (hx : N.mem x r) : Ob_d p x :=
    Classical.byContradiction fun h => no ⟨x, hx, h⟩
  obtain ⟨v, hv⟩ := ZF.exists_omega W
  have om := image_omega_kp_l Subtype.val inner.inj inner.full W (ZF.modelsKP Z) hv
  obtain rfl := reals.1.eq_l Z.1 om
  obtain ⟨d, _, hd⟩ := hv.1.1
  obtain ⟨A, sub, col⟩ := color_of_all_ob W hv d cover
  have bad := (color_image inner W Z col).not_ub CM reals (d := d.val) hd
  obtain ⟨q,T,hq,ht,all⟩ := trace
  obtain rfl := seed.unique Z (S' := T) ⟨q,hq,ht⟩
  have ext : M.MemberSubset A.val r.val := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (inner.full A x).mp hx
    exact sub y hy
  exact bad ((good _).mp ((all _).mpr ⟨ext, A.property⟩)).2

end UltimateL.Intro
