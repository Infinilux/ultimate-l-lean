import UltimateL_WoodinRStarHartogs
import UltimateL_WoodinFixedHCSentence
import UltimateL_WoodinSingletonHomBirth

/-!
# The parameter and the actual HC domain at a new derived model

The ground of the collapse is allowed to be external to N. The two
maps are E → V ← N, member-full, with the image of the bounded union
of reals equal to the image of the real set of N. No map M → N and
no assumption identifying HC with all of HC of V or E is made.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures UltimateL.Intro.RankMarker
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e
variable {N V : Structure.{0}} (ZN : N.Models ZF) (ZV : V.Models ZF)
    (i : FullMap E V) (j : FullMap N V) {Ω R : N.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZN)) Ω R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZN)) Ω)
    {Rₑ : E.Domain} (star : ∀ x, E.mem x Rₑ ↔ StandardRStar Z w δ P U G x)
    (align : i.map Rₑ = j.map R)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

/-- The image in the joint background of the literal union of bounded
HC domains. In particular, this is not the HC of the full collapse. -/
def HCStarImage (e : FullMap M E) (i : FullMap E V) (z : V.Domain) : Prop :=
  ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e, ∃ y, Kh_counted_d (s.j.map w) y ∧
    i.map (s.i.map y) = z

include hi g eg ZV real dc star align in
theorem hc_star_eq_original (hw : M.IsOmega w) (od : M.IsOrdinal δ) (z : V.Domain) :
    HCStarImage (w:=w) (δ:=δ) C e i z ↔ ∃ y, Kh_counted_d Ω y ∧ j.map y = z := by
  obtain ⟨f,h,idx⟩ := kc_index_exists_l ZN real.1
  obtain ⟨a,b,pair⟩ := kc_index_exists_l Z hw
  have comm (t : Stage) :
      let u := t.i.composed i
      u.map (t.j.map w) = j.map Ω ∧ u.map (t.j.map a) = j.map f ∧ u.map (t.j.map b) = j.map h := by
    intro u
    let W := ZFC.models_zf_l t.zfc
    have tw := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
    have vw := image_omega_kp_l u.map u.inj u.full W (ZF.modelsKP ZV) tw
    have nw := image_omega_kp_l j.map j.inj j.full ZN (ZF.modelsKP ZV) real.1
    have eq := vw.eq_l ZV.1 nw
    have po := (pair.image_l Z W t.j.map t.j.inj t.j.full hw).image_l W ZV u.map u.inj u.full tw
    rw [eq] at po
    exact ⟨eq,gh_index_unique ZV po (idx.image_l ZN ZV j.map j.inj j.full real.1)⟩
  constructor
  · rintro ⟨t,y,cnt,rfl⟩
    let W := ZFC.models_zf_l t.zfc
    let u := t.i.composed i
    have tw := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
    have reach r (fr : Fn0_d (t.j.map w) (t.j.map w) r) :
        ∃ s, N.mem s R ∧ j.map s = u.map r := by
      have mem := (star _).mpr (standard_of_stage C hi g eg hw od t fr)
      exact (j.full R _).mp (align ▸ i.mem.mpr mem)
    obtain ⟨sw,sf,sg⟩ := comm t
    exact bounded_hc_return W ZN ZV u j tw real dc
      (pair.image_l Z W t.j.map t.j.inj t.j.full hw) idx sw sf sg reach cnt
  · rintro ⟨x,⟨T,r,cover⟩,rfl⟩
    obtain ⟨o,no,ow⟩ := real.1.1.1
    obtain ⟨d,D,F,bf,low⟩ := kc_object_encode_l ZN real.1 ow idx cover
    have dr := (real.2 d).mpr (fn0_function_l (ZF.modelsKP ZN) bf.1)
    obtain ⟨c,cr,cd⟩ := (i.full Rₑ _).mp (align.symm ▸ j.mem.mpr dr)
    obtain ⟨_,_,_,_,lt,_,_,_⟩ := (star _).mp cr
    obtain ⟨s,_⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) hi g eg hw od lt
    obtain ⟨t,_,d',fd,ec⟩ := (standard_after_iff C hi g eg hw od s c).mp ((star c).mp cr)
    let u := t.i.composed i
    have eq : u.map d' = j.map d := (congrArg i.map ec).trans cd
    have up := low.image_l ZN ZV j.map j.inj j.full
    obtain ⟨sw,sf,sg⟩ := comm t
    rw [← sw,← sf,← sg,← eq] at up
    have empty (p : V.Domain) : ¬ V.mem p (j.map o) := by
      intro po
      obtain ⟨v,hv,_⟩ := (j.full o _).mp po
      exact no v hv
    let W := ZFC.models_zf_l t.zfc
    have tw := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
    have dc' := ZFC.dc_l (kp_pair_l (ZF.modelsKP W)) t.zfc tw
    exact ⟨t,hc_return_of_single_root_code W ZV u tw dc'
      (pair.image_l Z W t.j.map t.j.inj t.j.full hw) fd empty up⟩

include hi g eg ZV real dc star align in
/-- Full two-predicate HC truth in the original model and on the
bounded union agree, including formulas with old HC parameters. -/
theorem hc_star_original_truth (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (A B : N.Domain) {n} (φ : HcTwoFormula n) (r : Fin n → N.Domain) :
    φ.truth (Kh_counted_d Ω) A B r ↔
      φ.truth (HCStarImage (w:=w) (δ:=δ) C e i) (j.map A) (j.map B) (j.map ∘ r) := by
  have hit := hc_star_eq_original C hi g eg ZN ZV i j real dc star align hw od
  induction φ with
  | falsum => rfl
  | equal a b => exact j.inj.eq_iff.symm
  | member a b => exact j.mem.symm
  | holds a b => cases a <;> exact j.mem.symm
  | neg φ ih => exact not_congr (ih r)
  | conj φ ψ ih jh => exact and_congr (ih r) (jh r)
  | existsE φ ih =>
    have move x : j.map ∘ Fin.cases x r = Fin.cases (j.map x) (j.map ∘ r) :=
      funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · rintro ⟨x,hx,hφ⟩
      exact ⟨j.map x,(hit _).mpr ⟨x,hx,rfl⟩,move x ▸ (ih (Fin.cases x r)).mp hφ⟩
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨y,hy,rfl⟩ := (hit x).mp hx
      exact ⟨y,hy,(ih (Fin.cases y r)).mpr ((move y).symm ▸ hφ)⟩

include hi g eg ZV real dc star align in
/-- The parameter is manufactured independently of B. The equivalence
holds even when j(B) is not yet known to lie in E. In a genuine new
derived model j maps into E itself and i can be the identity. -/
theorem marked_hc_star_parameter (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (od : M.IsOrdinal δ) (wd : M.mem w δ)
    {x f h : N.Domain} (xr : N.mem x R) (idx : Kc_index_d IN Ω f h) :
    ∃ A, RStarHomBirth C hi g (e:=e) A ∧ (∀ y, V.mem y (i.map A) ↔ y = j.map x) ∧
      ∀ B, N.MemberSubset B R →
        (GhFixedGoal (M:=N) x f h B R ↔
          ghMarkedTwo.truth (HCStarImage (w:=w) (δ:=δ) C e i) (i.map A) (j.map B) Fin.elim0) := by
  obtain ⟨r,rR,eq⟩ := (i.full Rₑ _).mp (align.symm ▸ j.mem.mpr xr)
  obtain ⟨A,aa⟩ := KP.exists_pair (ZF.modelsKP ZE) r r
  have one y : E.mem y A ↔ y = r := (aa y).trans or_self_iff
  have up y : V.mem y (i.map A) ↔ y = j.map x := by
    rw [← eq]
    constructor
    · intro hy
      obtain ⟨b,ba,rfl⟩ := (i.full A y).mp hy
      exact congrArg i.map ((one b).mp ba)
    · rintro rfl
      exact i.mem.mpr ((one r).mpr rfl)
  refine ⟨A,rstar_singleton_birth C hi g eg count hw od wd ((star r).mp rR) one,up,?_⟩
  obtain ⟨a,ax⟩ := KP.exists_pair (ZF.modelsKP ZN) x x
  have low y : N.mem y a ↔ y = x := (ax y).trans or_self_iff
  have same : i.map A = j.map a := ZV.1.eq_of_same_members _ _ fun y => by
    rw [up]
    constructor
    · rintro rfl
      exact j.mem.mpr ((low x).mpr rfl)
    · intro hy
      obtain ⟨b,ba,rfl⟩ := (j.full a y).mp hy
      exact congrArg j.map ((low b).mp ba)
  intro B sub
  have row : j.map ∘ (Fin.elim0 : Fin 0 → N.Domain) = Fin.elim0 := funext (fun z => z.elim0)
  rw [same,← row]
  exact (gh_fixed_hc_sentence ZN real dc idx xr sub low).symm.trans
    (hc_star_original_truth C hi g eg ZN ZV i j real dc star align hw od a B ghMarkedTwo Fin.elim0)

#print axioms hc_star_eq_original
#print axioms hc_star_original_truth
#print axioms marked_hc_star_parameter

end UltimateL.Intro.WeakCollapse.ProductLevy
