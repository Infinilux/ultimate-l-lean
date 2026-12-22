import UltimateL_PrelimForces
import UltimateL_PrelimNamesFailure
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.Forcing.Reflection.Criterion

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}
    (Z : M.Models ZF) (Y : N.Models ZF) (H : D.Models ZF)
    (j : M.Domain → N.Domain) (el : Pe_d (M:=M) (N:=N) j)
    (e : N.Domain → D.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, D.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {B R z p s t V : M.Domain}

/-- The matrix parameter comes first, the name of the offending
witness is then pushed in front of it. -/
def argumentPair (M : Structure) (a x : M.Domain) : Env M 2 :=
  (⟨fun _ => a,fun _ => a⟩ : Env M 1).push x

noncomputable def reject (φ : Delta0BinarySchema 1) : Formula 1 2 :=
  .forallE (.neg φ.code.erase)

noncomputable def Rejects (M : Structure) (B R z p : M.Domain)
    (φ : Delta0BinarySchema 1) (s t : M.Domain) : Prop :=
  Forces_d M B R z (reject φ) (argumentPair M s t) p

theorem reject_iff (φ : Delta0BinarySchema 1) (a x : M.Domain) :
    Formula.satisfies (argumentPair M a x) (reject φ) ↔
      ∀ y, ¬ Formula.satisfies ((argumentPair M a x).push y) φ.code.erase := by
  simp only [reject,Formula.satisfies_forall_iff,Formula.satisfies_neg_iff]

theorem value_pair {G : M.Domain → Prop} {a x : (extension_l M Z B R z G).Domain}
    (sa : Qval_d M B R z G s a) (tx : Qval_d M B R z G t x) :
    ∀ l, Qval_d M B R z G ((argumentPair M s t).bound l)
      ((argumentPair (extension_l M Z B R z G) a x).bound l) :=
  Fin.cases tx (fun _ => sa)

/-- Start from an actual failure in the original extension, *not* a
postulated name of a witness. Take the condition and the offending
name before making the reflection cut. -/
theorem original_failure (O : Cond_order_d M B R z) {G} (g : Generic_d M B R z G)
    (φ : Delta0BinarySchema 1) {a : (extension_l M Z B R z G).Domain}
    (sa : Qval_d M B R z G s a)
    (bad : ¬ ∀ x, ∃ y, Formula.satisfies
      ((argumentPair (extension_l M Z B R z G) a x).push y) φ.code.erase) :
    ∃ p t, G p ∧ Name_d M B t ∧ Rejects M B R z p φ s t := by
  obtain ⟨x,hx⟩ := Classical.not_forall.mp bad
  obtain ⟨t,nt,tx⟩ := value_name_l x
  have h := (reject_iff φ a x).mpr (fun y hy => hx ⟨y,hy⟩)
  obtain ⟨p,hp,f⟩ := (forcing_closed_truth_l Z O g (reject φ) φ.code.closed
    (argumentPair M s t) _ (value_pair Z sa tx)).mpr h
  exact ⟨p,t,hp,nt,f⟩

theorem rejected_generic (O : Cond_order_d M B R z) {G} (g : Generic_d M B R z G)
    (φ : Delta0BinarySchema 1) {a x : (extension_l M Z B R z G).Domain}
    (sa : Qval_d M B R z G s a) (tx : Qval_d M B R z G t x)
    (gp : G p) (f : Rejects M B R z p φ s t) :
    ∀ y, ¬ Formula.satisfies ((argumentPair (extension_l M Z B R z G) a x).push y)
      φ.code.erase :=
  (reject_iff φ a x).mp ((forcing_closed_truth_l Z O g (reject φ) φ.code.closed
    (argumentPair M s t) _ (value_pair Z sa tx)).mp ⟨p,gp,f⟩)

include Y H ei ef

theorem pull_name {A u : N.Domain} (acc : Acc (Relation.TransGen N.mem) u)
    (h : Name_d D (e A) (e u)) : Name_d N A u := by
  induction acc with
  | intro u _ ih =>
    apply (name_unfold_l N (name_ops_l N Y) A u).mpr
    intro q hq
    obtain ⟨v,b,pair,hb,n⟩ := (name_unfold_l D (name_ops_l D H) _ _).mp h (e q)
      ((image_member_l e ei ef).mpr hq)
    obtain ⟨t,c,tc,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Y) H.1 e ei ef pair
    exact ⟨t,c,tc,(image_member_l e ei ef).mp hb,
      ih t (entry_descent_l N ⟨q,tc,hq⟩) n⟩

theorem pull_rejection (wf : WellFounded N.mem) {A T u q a x : N.Domain}
    (O : Cond_order_d N A T u) (O' : Cond_order_d D (e A) (e T) (e u))
    (φ : Delta0BinarySchema 1) (ha : Name_d D (e A) (e a))
    (hx : Name_d D (e A) (e x)) (hq : N.mem q A) (hne : q ≠ u)
    (f : Rejects D (e A) (e T) (e u) (e q) φ (e a) (e x)) :
    Name_d N A a ∧ Name_d N A x ∧ Rejects N A T u q φ a x := by
  have an := pull_name Y H e ei ef (wf.apply a).transGen ha
  have xn := pull_name Y H e ei ef (wf.apply x).transGen hx
  have names : ∀ t : Term 2, Name_d N A (t.eval (argumentPair N a x)) :=
    name_push (ρ:=⟨fun _ => a,fun _ => a⟩) (fun t => by cases t <;> exact an) xn
  refine ⟨an,xn,all_bounded_force_down Y H e ei ef wf O O' (.neg φ.delta0)
    (argumentPair N a x) names hq hne ?_⟩
  unfold argumentPair
  rw [image_env_push_l]
  exact f

omit H ei ef
include Z el

theorem elementary_order (O : Cond_order_d M B R z) : Cond_order_d N (j B) (j R) (j z) := by
  let ρ := (((⟨fun _ => B,fun _ => B⟩ : Env M 1).push R).push z)
  exact (cond_order_sat_l Y.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest).mp
    ((el _ (cond_order_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
      ((cond_order_sat_l Z.1 ρ (.bound 2) (.bound 1) .newest).mpr O))

theorem elementary_name : Name_d M B s ↔ Name_d N (j B) (j s) := by
  let ρ := (⟨fun _ => B,fun _ => B⟩ : Env M 1).push s
  exact (name_sat_l M Z.1 ρ (.bound 1) .newest).symm.trans
    ((el _ (name_m_freeClosed _ _ rfl rfl) ρ).trans
      (name_sat_l N Y.1 (image_env_l j ρ) (.bound 1) .newest))

omit el Y

noncomputable def witnessArgs : Fin 2 → Term 7 :=
  Fin.cases .newest (fun _ => .bound 2)

noncomputable def witnessCode (φ : Delta0BinarySchema 1) : Formula 1 6 :=
  .existsE (.conj (.mem .newest (.bound 1))
    (.conj (name_m (.bound 6) .newest)
      (force_at_m (reject φ) witnessArgs (.bound 6) (.bound 5) (.bound 4) (.bound 3))))

omit Z in
theorem witness_closed (φ : Delta0BinarySchema 1) : (witnessCode φ).FreeClosed :=
  ⟨⟨rfl,rfl⟩,name_m_freeClosed _ _ rfl rfl,
    force_at_closed_l _ _ _ _ _ _ φ.code.closed (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl⟩

def witnessEnv (M : Structure) (B R z p s V : M.Domain) : Env M 6 :=
  (((((⟨fun _ => B,fun _ => B⟩ : Env M 1).push R).push z).push p).push s).push V

theorem witness_iff (φ : Delta0BinarySchema 1) :
    Formula.satisfies (witnessEnv M B R z p s V) (witnessCode φ) ↔
      ∃ t, M.mem t V ∧ Name_d M B t ∧ Rejects M B R z p φ s t := by
  apply (Formula.satisfies_exists_iff _ _).trans
  refine exists_congr fun t => ?_
  let ρ := (witnessEnv M B R z p s V).push t
  refine (Formula.satisfies_conj_iff ρ _ _).trans (and_congr
    (Formula.satisfies_mem_iff ρ .newest (.bound 1)) ((Formula.satisfies_conj_iff ρ _ _).trans
      (and_congr (name_sat_l M Z.1 ρ (.bound 6) .newest) ?_)))
  apply (force_at_sat_l (reject φ) ρ witnessArgs (.bound 6) (.bound 5) (.bound 4) (.bound 3)).trans
  exact forces_env_l Z.1 (reject φ) φ.code.closed _ (argumentPair M s t)
    (Fin.cases rfl (fun _ => rfl)) p

include Y el in
/-- Pull back the existence of a counterexample name. In particular
the original name need not be an element of the elementary submodel. -/
theorem elementary_rejection (φ : Delta0BinarySchema 1) :
    (∃ t, M.mem t V ∧ Name_d M B t ∧ Rejects M B R z p φ s t) ↔
      ∃ y, N.mem y (j V) ∧ Name_d N (j B) y ∧ Rejects N (j B) (j R) (j z) (j p) φ (j s) y := by
  refine (witness_iff Z φ).symm.trans
    ((el _ (witness_closed φ) (witnessEnv M B R z p s V)).trans ?_)
  have eq : image_env_l j (witnessEnv M B R z p s V) =
      witnessEnv N (j B) (j R) (j z) (j p) (j s) (j V) := by
    unfold witnessEnv
    simp only [image_env_push_l]
    rfl
  rw [eq]
  exact witness_iff Y (B:=j B) (R:=j R) (z:=j z) (p:=j p) (s:=j s) (V:=j V) φ

include Y el H ei ef in
theorem collapse_rejection (wf : WellFounded N.mem)
    (O : Cond_order_d M B R z) (O' : Cond_order_d D (e (j B)) (e (j R)) (e (j z)))
    (hp : M.mem p B) (hn : p ≠ z)
    (φ : Delta0BinarySchema 1) (hs : Name_d D (e (j B)) (e (j s)))
    {w : D.Domain} (wv : D.mem w (e (j V))) (hw : Name_d D (e (j B)) w)
    (f : Rejects D (e (j B)) (e (j R)) (e (j z)) (e (j p)) φ (e (j s)) w) :
    Name_d M B s ∧ ∃ t, M.mem t V ∧ Name_d M B t ∧ Rejects M B R z p φ s t := by
  obtain ⟨y,hy,rfl⟩ := (ef (j V) w).mp wv
  obtain ⟨n,m,r⟩ := pull_rejection Y H e ei ef wf
    (elementary_order Z Y j el O) O' φ hs hw ((elementary_mem el).mpr hp)
    (fun h => hn (el.injective_l Z.1 Y.1 h)) f
  exact ⟨(elementary_name Z Y j el).mpr n,
    (elementary_rejection Z Y j el φ).mpr ⟨y,hy,m,r⟩⟩

end UltimateL.Prelim
