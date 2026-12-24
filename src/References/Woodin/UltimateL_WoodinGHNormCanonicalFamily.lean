import UltimateL_WoodinGHNormFamilyMinimum
import UltimateL_WoodinGHRealPin

/-! The proof-certificate route to a genuine Δ²₁ family. A valid
certificate can be used to separate the actual family, but is not a
parameter of either of the two defining real templates. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Real-variable reindexing also reindexes the bounded atoms. The
oracle is kept fixed and is not inserted as an additional parameter. -/
noncomputable def ghNormRtRename : {n m : Nat} → (Fin n → Fin m) → Rt_form_m n → Rt_form_m m
  | _,_,_,.falsum => .falsum
  | _,_,g,.equal a b => .equal (g a) (g b)
  | _,_,g,.member a b => .member (g a) (g b)
  | _,_,g,.holds a => .holds (g a)
  | _,_,g,.bounded φ hc hd =>
    .bounded (φ.bind (fun i => .bound (g i)))
      ((Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) φ).mpr hc)
      (hd.bind_l _)
  | _,_,g,.neg φ => .neg (ghNormRtRename g φ)
  | _,_,g,.conj φ ψ => .conj (ghNormRtRename g φ) (ghNormRtRename g ψ)
  | _,_,g,.existsR φ => .existsR (ghNormRtRename (Fin.cases 0 (fun i => (g i).succ)) φ)
  | _,_,g,.forallR φ => .forallR (ghNormRtRename (Fin.cases 0 (fun i => (g i).succ)) φ)

theorem gh_norm_rt_rename {n m : Nat} (A R : M.Domain) (φ : Rt_form_m n)
    (g : Fin n → Fin m) (v : Fin m → M.Domain) :
    Rt_truth_d A R (ghNormRtRename g φ) v ↔ Rt_truth_d A R φ (v ∘ g) := by
  induction φ generalizing m with
  | falsum => exact Iff.rfl
  | equal => exact Iff.rfl
  | member => exact Iff.rfl
  | holds => exact Iff.rfl
  | bounded φ hc hd =>
    exact Formula.satisfies_bind ⟨v,fun _ => A⟩ (fun i => .bound (g i)) φ
  | neg φ ih => exact not_congr (ih ..)
  | conj φ ψ ih jh => exact and_congr (ih ..) (jh ..)
  | existsR φ ih =>
    apply exists_congr
    intro r
    refine and_congr Iff.rfl ((ih _ _).trans ?_)
    have eq : Fin.cases r v ∘ Fin.cases 0 (fun i => (g i).succ) = Fin.cases r (v ∘ g) :=
      funext (Fin.cases rfl (fun _ => rfl))
    rw [eq]
  | forallR φ ih =>
    apply forall_congr'
    intro r
    refine forall_congr' fun (_ : M.mem r R) => (ih _ _).trans ?_
    have eq : Fin.cases r v ∘ Fin.cases 0 (fun i => (g i).succ) = Fin.cases r (v ∘ g) :=
      funext (Fin.cases rfl (fun _ => rfl))
    rw [eq]

def GhNormCertValid (R x f g : M.Domain) (valid : Rt_form_m 3) (H : M.Domain) : Prop :=
  M.MemberSubset H R ∧ Rt_truth_d H R valid (fun i => [x,f,g].get i)

def GhNormCertValue (R x f g : M.Domain) (eval : Rt_form_m 4) (H u : M.Domain) : Prop :=
  Rt_truth_d H R eval (Fin.cases u (fun i => [x,f,g].get i))

def GhNormCertPassingRow (w R I x f g : M.Domain) (eval : Rt_form_m 4) (H : M.Domain) : Prop :=
  ∃ r E, M.mem r R ∧ M.MemberSubset E R ∧
    (∀ t, M.mem t R → (M.mem t E ↔
      ∃ c, M.mem c R ∧ GhCodePair w f g r t c ∧ GhNormCertValue R x f g eval H c)) ∧
    GhFixedGoal (M:=M) x f g E R ∧
    ∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B

def GhNormCanonical (w R I x f g D : M.Domain) : Prop :=
  M.MemberSubset D R ∧
  GhSigmaAt (M:=M) R (fun i : Fin 3 => [x,f,g].get i) (fun z => M.mem z D) ∧
  GhSigmaAt (M:=M) R (fun i : Fin 3 => [x,f,g].get i) (fun z => ¬ M.mem z D) ∧
  GhNormFamilyCoinitial Z w R I x f g D

/-! The remaining certificate theorem must supply an actual passing
valid witness and agreement for all witnesses. Neither D nor a chosen E
is an input to `valid`/`eval`; those have only the written real slots.
The certificate realization is kept distinct from this syntactic step. -/
set_option maxHeartbeats 1450000 in
theorem gh_norm_canonical_from_certificates {w R I x f g : M.Domain}
    (valid : Rt_form_m 3) (eval : Rt_form_m 4)
    (exists_pass : ∃ H, GhNormCertValid R x f g valid H ∧ GhNormCertPassingRow Z w R I x f g eval H)
    (agree : ∀ H H', GhNormCertValid R x f g valid H → GhNormCertValid R x f g valid H' →
      ∀ c, M.mem c R → (GhNormCertValue R x f g eval H c ↔ GhNormCertValue R x f g eval H' c)) :
    ∃ D, GhNormCanonical Z w R I x f g D := by
  obtain ⟨H,hH,r,E,rr,er,row,hit,least⟩ := exists_pass
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  let t : Fin 4 → Term 6 := Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  let φ : UnarySchema 5 := ⟨closedₛ[rt_lower_closed_l eval (.bound 1) (.bound 2)
      t rfl rfl (Fin.cases rfl (fun _ => rfl))] rt_lower_m eval (.bound 1) (.bound 2) t⟩
  let ρ : Env M 5 := ⟨Fin.cases H (Fin.cases R v),fun _ => R⟩
  obtain ⟨D,law⟩ := ZF.separates_l Z φ ρ R
  have read z : M.mem z D ↔ M.mem z R ∧ GhNormCertValue R x f g eval H z := by
    refine (law z).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,rt_lower_sat_l Z.1]
    have a : (fun i => (t i).eval (ρ.push z)) =
        Fin.cases z v := funext (Fin.cases rfl (fun _ => rfl))
    exact Iff.of_eq (congrArg (Rt_truth_d H R eval) a)
  have args H' c : Rt_truth_d H' R (ghNormRtRename Fin.succ valid) (Fin.cases c v) ↔
      Rt_truth_d H' R valid v := by
    simpa only [Function.comp_def, Fin.cases_succ] using
      (gh_norm_rt_rename H' R valid Fin.succ (Fin.cases c v))
  refine ⟨D,fun z hz => ((read z).mp hz).1,?_,?_,?_⟩
  · refine ⟨.conj (ghNormRtRename Fin.succ valid) eval,?_⟩
    intro z zr
    constructor
    · intro zd
      exact ⟨H,hH.1,(args H z).mpr hH.2,((read z).mp zd).2⟩
    · rintro ⟨H',hsub,hval,hread⟩
      exact (read z).mpr ⟨zr,(agree H H' hH ⟨hsub,(args H' z).mp hval⟩ z zr).mpr hread⟩
  · refine ⟨.conj (ghNormRtRename Fin.succ valid) (.neg eval),?_⟩
    intro z zr
    constructor
    · intro no
      exact ⟨H,hH.1,(args H z).mpr hH.2,fun y => no ((read z).mpr ⟨zr,y⟩)⟩
    · rintro ⟨H',hsub,hval,hread⟩ yes
      exact hread ((agree H H' hH ⟨hsub,(args H' z).mp hval⟩ z zr).mp ((read z).mp yes).2)
  · have row' : GhNormFamilyRow (M:=M) w R f g D r E :=
      ⟨er,fun t tr => (row t tr).trans (exists_congr fun c => by
        constructor
        · rintro ⟨cr,gc,hc⟩
          exact ⟨(read c).mpr ⟨cr,hc⟩,gc⟩
        · rintro ⟨cd,gc⟩
          exact ⟨((read c).mp cd).1,gc,((read c).mp cd).2⟩)⟩
    exact gh_norm_family_coinitial_of_keep Z (r:=r) (E:=E) ⟨rr,row',hit,least⟩

theorem gh_norm_canonical_minimum {w R I x f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (valid : Rt_form_m 3) (eval : Rt_form_m 4)
    (exists_pass : ∃ H, GhNormCertValid R x f g valid H ∧ GhNormCertPassingRow Z w R I x f g eval H)
    (agree : ∀ H H', GhNormCertValid R x f g valid H → GhNormCertValid R x f g valid H' →
      ∀ c, M.mem c R → (GhNormCertValue R x f g eval H c ↔ GhNormCertValue R x f g eval H' c)) :
    ∃ D r E A S U β ζ, GhNormCanonical Z w R I x f g D ∧
      GhNormKeep Z w R I x f g D r E ∧ GhSlidingMinimum Z w R I x f g E A S U β ζ := by
  obtain ⟨D,canon⟩ := gh_norm_canonical_from_certificates Z valid eval exists_pass agree
  obtain ⟨H,hH,r,E,rr,er,row,hit,least⟩ := exists_pass
  obtain ⟨r,E,A,S,U,β,ζ,keep,cut⟩ := gh_norm_family_minimum Z real ad dc idx finite xr mn ⟨E,er,hit⟩ canon.2.2.2
  exact ⟨D,r,E,A,S,U,β,ζ,canon,keep,cut⟩

#print axioms gh_norm_rt_rename
#print axioms gh_norm_canonical_from_certificates
#print axioms gh_norm_canonical_minimum
end UltimateL.Intro.RankMarker
