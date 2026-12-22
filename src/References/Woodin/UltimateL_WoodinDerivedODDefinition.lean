import UltimateL_Intro_Ultimate
import YesMetaZFC.SetTheory.InnerModel.OD.Separation

/-! # Transporting a native ordinal definition to the collapse

A formula in the relative Jensen model is translated to the ambient
first-order language by guarding every quantifier with the actual
relative class predicate. Its seed may be new: if that seed is itself
ambient OD its definition can be substituted. No native choice is
needed, and mere transitivity of the seed is not a definability claim.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Relative
universe u

noncomputable def derivedGuard_m : {n d : Nat} → Formula 1 n → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _ => .falsum
  | _, _, .truth, _, _ => .truth
  | _, _, .mem x y, _, e => .mem (x.bind e) (y.bind e)
  | _, _, .atom r h v, _, e => .atom r h (v.bind e)
  | _, _, .neg φ, S, e => .neg (derivedGuard_m φ S e)
  | _, _, .conj φ ψ, S, e => .conj (derivedGuard_m φ S e) (derivedGuard_m ψ S e)
  | _, _, .disj φ ψ, S, e => .disj (derivedGuard_m φ S e) (derivedGuard_m ψ S e)
  | _, _, .imp φ ψ, S, e => .imp (derivedGuard_m φ S e) (derivedGuard_m ψ S e)
  | _, _, .iff φ ψ, S, e => .iff (derivedGuard_m φ S e) (derivedGuard_m ψ S e)
  | _, _, .existsE φ, S, e => .existsE (.conj (la_m S.weaken .newest)
      (derivedGuard_m φ S.weaken (Fin.cases .newest (fun i => (e i).weaken))))
  | _, _, .forallE φ, S, e => .forallE (.imp (la_m S.weaken .newest)
      (derivedGuard_m φ S.weaken (Fin.cases .newest (fun i => (e i).weaken))))

theorem derivedGuard_closed {n d} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (S : Term d) (e : Fin n → Term d) (hs : S.freeSupport = []) (he : ∀ i, (e i).freeSupport = []) :
    (derivedGuard_m φ S e).FreeClosed := by
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case falsum | truth => trivial
  case mem x y =>
    exact ⟨(Definitional.Term.freeSupport_bind_of_closed e he x).trans hφ.1,
      (Definitional.Term.freeSupport_bind_of_closed e he y).trans hφ.2⟩
  case atom r h v =>
    simp only [derivedGuard_m,Definitional.Formula.FreeClosed]
    exact (Definitional.TermVector.freeClosed_bind_iff_of_closed e he v).mpr hφ
  case neg φ ih => exact ih hφ S e hs he
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    exact ⟨ih hφ.1 S e hs he,jh hφ.2 S e hs he⟩
  case existsE φ ih | forallE φ ih =>
    exact ⟨la_m_freeClosed _ _ (by simpa only [Definitional.Term.freeSupport_weaken]) rfl,
      ih hφ _ _ (by simpa only [Definitional.Term.freeSupport_weaken]) (Fin.cases rfl
        (fun i => by simpa only [Fin.cases_succ,Definitional.Term.freeSupport_weaken] using he i))⟩

variable {M : Structure.{u}} (Z : M.Models ZF) {S : M.Domain} (hs : M.TransitiveSet S)
local_alias "N" => relativeModel Z S
local_alias "V" => (Subtype.val : (relativeModel Z S).Domain → M.Domain)

include hs in
theorem derivedGuard_truth {n d} (φ : Formula 1 n)
    (ρ : Env N n) (η : Env M d) (T : Term d) (e : Fin n → Term d)
    (seed : T.eval η = S) (bound : ∀ i, (e i).eval η = V (ρ.bound i))
    (free : ∀ i, η.free i = V (ρ.free i)) :
    Formula.satisfies η (derivedGuard_m φ T e) ↔ Formula.satisfies ρ φ := by
  have terms {n d} (e : Fin n → Term d) (ρ : Env N n) (η : Env M d)
      (b : ∀ i, (e i).eval η = V (ρ.bound i)) (f : ∀ i, η.free i = V (ρ.free i)) (t : Term n) :
      (t.bind e).eval η = V (t.eval ρ) := by
    cases t
    · exact b _
    · exact f _
  have all {x : N.Domain} {a : M.Domain} (h : M.mem a x.val) : La_d S a :=
    la_transitive_l S (ZF.models_kpi_l Z) hs x.property h
  induction φ generalizing d with
  | falsum | truth => simp only [derivedGuard_m,Formula.satisfies_falsum_iff,Formula.satisfies_truth_iff]
  | mem x y => simp only [derivedGuard_m,Formula.satisfies_mem_iff,terms e ρ η bound free]; rfl
  | atom r h args =>
    cases r
    · simp only [derivedGuard_m,Formula.satisfies_atom_extensionalEq_iff,
        Definitional.TermVector.get_bind,terms e ρ η bound free]
      constructor
      · intro f a
        exact f a.val
      · intro f a
        exact ⟨fun h => (f ⟨a,all h⟩).mp h,fun h => (f ⟨a,all h⟩).mpr h⟩
    · simp only [derivedGuard_m,Formula.satisfies_atom_subset_iff,
        Definitional.TermVector.get_bind,terms e ρ η bound free]
      exact ⟨fun f a => f a.val,fun f a h => f ⟨a,all h⟩ h⟩
  | neg φ ih =>
    exact not_congr (ih ρ η T e seed bound free)
  | conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    have a := ih ρ η T e seed bound free
    have b := jh ρ η T e seed bound free
    simp only [derivedGuard_m,Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,
      Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,a,b]
  | existsE φ ih | forallE φ ih =>
    let r : Fin (_+1) → Term (d+1) := Fin.cases .newest (fun i => (e i).weaken)
    have next (x : N.Domain) :
        Formula.satisfies (η.push x.val) (derivedGuard_m φ T.weaken r) ↔ Formula.satisfies (ρ.push x) φ :=
      ih (ρ.push x) (η.push x.val) _ r (by simpa only [Definitional.Term.eval_weaken])
        (Fin.cases rfl (fun i => by
          change ((e i).weaken).eval (η.push x.val) = V (ρ.bound i)
          simpa only [Definitional.Term.eval_weaken] using bound i)) free
    have guard (a : M.Domain) : Formula.satisfies (η.push a) (la_m T.weaken .newest) ↔ La_d S a := by
      simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest,seed] using
        (la_sat_l (ZF.modelsKP Z) (η.push a) T.weaken .newest)
    simp only [derivedGuard_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,guard]
    first
    | exact ⟨fun ⟨a,ha,h⟩ => ⟨⟨a,ha⟩,(next ⟨a,ha⟩).mp h⟩,fun ⟨a,h⟩ =>
        ⟨a.val,a.property,(next a).mpr h⟩⟩
    | exact ⟨fun h a => (next a).mp (h a.val a.property),fun h a ha =>
        (next ⟨a,ha⟩).mpr (h ⟨a,ha⟩)⟩

include hs in
/-- Native OD becomes ambient OD[S] by an actual finite formula
translation. This statement itself does not require the seed to be OD. -/
theorem ambient_ob_of_native_od (x : N.Domain) (od : Od_d (M:=N) x) :
    Ob_d S x.val := by
  let W := la_model_zf_l S Z hs
  obtain ⟨n,φ,ρ,ord,defn⟩ := (od_iff_external_l W).mp od
  let η := image_env_l V ρ
  let terms : Fin (n+1) → Term (n+2) := Fin.cases .newest (fun i => .bound ⟨i.val+2, by omega⟩)
  let ψ : BinarySchema n := ⟨closedₛ[⟨la_m_freeClosed _ _ rfl rfl,
      derivedGuard_closed φ.code.erase φ.code.closed _ terms rfl (Fin.cases rfl (fun _ => rfl))⟩]
    .conj (la_m (.bound 1) .newest) (derivedGuard_m φ.code.erase (.bound 1) terms)⟩
  have ao i : M.IsOrdinal (η.bound i) :=
    (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) V
      (fun _ _ => Subtype.ext) (la_full_l S (ZF.models_kpi_l Z) hs)).mp (ord i)
  refine ob_source_l Z ψ η ao (fun y => ?_)
  have rd : ψ.denote η S y ↔ La_d S y ∧
      Formula.satisfies ((η.push S).push y) (derivedGuard_m φ.code.erase (.bound 1) terms) := by
    simp only [ψ,schema_read,Formula.satisfies_conj_iff,la_sat_l (ZF.modelsKP Z)]
    rfl
  have test (h : La_d S y) :
      Formula.satisfies ((η.push S).push y) (derivedGuard_m φ.code.erase (.bound 1) terms) ↔ y = x.val :=
    (derivedGuard_truth Z hs φ.code.erase (ρ.push ⟨y,h⟩) _ _ terms rfl (Fin.cases rfl (fun _ => rfl)) (fun _ => rfl)).trans
      ((UnarySchema.denote_iff φ ρ ⟨y,h⟩).symm.trans ((defn ⟨y,h⟩).trans
        ⟨congrArg V,fun e => Subtype.ext e⟩))
  exact rd.trans ⟨fun ⟨h,k⟩ => (test h).mp k,fun e => by subst y; exact ⟨x.property,(test x.property).mpr rfl⟩⟩

include hs in
/-- If the relative seed has its own ambient ordinal definition,
a native OD object has a genuinely ambient ordinal definition. -/
theorem ambient_od_of_native_od_of_od_seed (odS : Od_d (M:=M) S)
    (x : N.Domain) (od : Od_d (M:=N) x) :
    Od_d (M:=M) x.val := by
  obtain ⟨w,hw⟩ := ZF.exists_omega Z
  exact (ob_ordinal_parameter_l Z (hw.isOrdinal (ZF.modelsKP Z))).mp
    (ob_trans_l Z (ob_of_od_l Z w odS) (ambient_ob_of_native_od Z hs x od))

section CanonicalSeed
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Intro

private set_predicate TopGammaSeed_d / topGammaSeed_m (X) in M using Z, Z.1, I :=
  ⟪∃ w R Γ p, baire_sat_l(w,R) ∧ TopGamma(w,R,Γ) ∧
    (∀ a, a ∈ p ↔ Formula.satisfies_extensionalEq_iff_eq(a,Γ) ∨ Formula.satisfies_extensionalEq_iff_eq(a,R)) ∧ Tc_d(p,X)⟫

/-- The exact seed for the topological Γ and all actual Baire reals
is parameter-free definable in the ambient ZF model. When the known
Γ=Hom* comparison is available, this is the actual Hom* seed. -/
theorem top_gamma_seed_is_ambient_od {w R Γ X : M.Domain} (reals : Baire_d I w R)
    (top : TopGamma (M:=M) w R Γ) (h : Seed (M:=M) Γ R X) :
    Od_d (M:=M) X := by
  let φ : UnarySchema 0 := ⟨closedₛ topGammaSeed_m .newest⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => X⟩
  have read y : φ.denote ρ y ↔ TopGammaSeed_d Z y := by
    simp only [φ,schema_read,topGammaSeed_sat_l Z]
    rfl
  apply od_parameter_free_l Z φ ρ
  intro y
  refine (read y).trans ⟨?_,?_⟩
  · rintro ⟨v,B,H,p,b,g,pair,tc⟩
    obtain rfl := b.1.eq_l Z.1 reals.1
    have br := ds_space_unique_l I Z.1 b.2 reals.2
    subst B
    have eq := Z.1.eq_of_same_members H Γ (fun a => (g a).trans (top a).symm)
    subst H
    exact Seed.unique Z ⟨p,pair,tc⟩ h
  · rintro rfl
    obtain ⟨p,pair,tc⟩ := h
    exact ⟨w,R,Γ,p,reals,top,pair,tc⟩

/-- A native OD object of the derived model for the canonical topological
pointclass is OD in the full collapse; no extra seed-definability
hypothesis is needed. -/
theorem ambient_od_of_native_od_of_top_gamma {w R Γ X : M.Domain} (reals : Baire_d I w R)
    (top : TopGamma (M:=M) w R Γ) (seed : Seed (M:=M) Γ R X)
    (x : (relativeModel Z X).Domain) (od : Od_d x) : Od_d x.val :=
  ambient_od_of_native_od_of_od_seed Z seed.transitive (top_gamma_seed_is_ambient_od Z reals top seed) x od

end CanonicalSeed
#print axioms derivedGuard_truth
#print axioms ambient_ob_of_native_od
#print axioms ambient_od_of_native_od_of_od_seed
#print axioms top_gamma_seed_is_ambient_od
#print axioms ambient_od_of_native_od_of_top_gamma
end UltimateL.Intro.WeakCollapse
