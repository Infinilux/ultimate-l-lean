import YesMetaZFC.Model.Forcing.Ground.AtomicImage
import YesMetaZFC.Model.Forcing.Ground.NameComparison
import YesMetaZFC.Model.Forcing.Truth.OrderCongruence
import YesMetaZFC.Model.SetTheory.ProjectBounded

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (Y : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B R z p s t : M.Domain}

include Z Y ei ef

theorem full_below {q : M.Domain} :
    Below_d M B R z q p ↔ Below_d N (e B) (e R) (e z) (e q) (e p) :=
  and_congr (image_member_l e ei ef).symm
    (and_congr (not_congr ei.eq_iff.symm)
      (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) Y.1 q p R))

theorem full_name (hs : Name_d M B s) : Name_d N (e B) (e s) := by
  obtain ⟨S,h,supp⟩ := hs
  exact ⟨e S,(image_member_l e ei ef).mpr h,
    (image_supp_l (ZF.modelsKP Z) Y.1 e ei ef).mp supp⟩

/-- Pull back an external equality certificate without requiring the
certificate set itself to lie in the image. Both matches descend on
the source subname of the first argument. -/
theorem full_eq (acc : Acc (Relation.TransGen M.mem) s)
    (hs : Name_d M B s) (ht : Name_d M B t) :
    Eq_force_d M B R z p s t ↔ Eq_force_d N (e B) (e R) (e z) (e p) (e s) (e t) := by
  refine ⟨image_eq_force_l (ZF.modelsKP Z) Y.1 e ei ef,?_⟩
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) Y.1
  induction acc generalizing t p with
  | intro s _ ih =>
    intro f
    obtain ⟨hp,l,r⟩ := (eq_force_unfold_l N Y (full_name Z Y e ei ef hs)
      (full_name Z Y e ei ef ht)).mp f
    refine (eq_force_unfold_l M Z hs ht).mpr ⟨(image_member_l e ei ef).mp hp,?_,?_⟩
    · intro a b ab q hq qb
      obtain ⟨w,x,y,wq,xy,wy,force⟩ := l (e a) (e b) ((ent _ _ _).mp ab) (e q)
        ((full_below Z Y e ei ef).mp hq) ((ent _ _ _).mp qb)
      obtain ⟨u,_,rfl⟩ := (ef B w).mp wq.1
      obtain ⟨v,c,vc,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) Y.1 e ei ef xy
      exact ⟨u,v,c,(full_below Z Y e ei ef).mpr wq,vc,(ent _ _ _).mpr wy,
        ih a (entry_descent_l M ab) (name_entry_l M hs ab).1 (name_entry_l M ht vc).1 force⟩
    · intro a b ab q hq qb
      obtain ⟨w,x,y,wq,xy,wy,force⟩ := r (e a) (e b) ((ent _ _ _).mp ab) (e q)
        ((full_below Z Y e ei ef).mp hq) ((ent _ _ _).mp qb)
      obtain ⟨u,_,rfl⟩ := (ef B w).mp wq.1
      obtain ⟨v,c,vc,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) Y.1 e ei ef xy
      exact ⟨u,v,c,(full_below Z Y e ei ef).mpr wq,vc,(ent _ _ _).mpr wy,
        ih v (entry_descent_l M vc) (name_entry_l M hs vc).1 (name_entry_l M ht ab).1 force⟩

theorem full_mem (acc : Acc (Relation.TransGen M.mem) s)
    (hs : Name_d M B s) (ht : Name_d M B t) :
    Mem_force_d M B R z p s t ↔
      Mem_force_d N (e B) (e R) (e z) (e p) (e s) (e t) := by
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) Y.1
  constructor
  · rintro ⟨hp,f⟩
    refine ⟨(image_member_l e ei ef).mpr hp,?_⟩
    intro y hy
    obtain ⟨q,_,rfl⟩ := (ef B y).mp hy.1
    obtain ⟨r,a,b,hr,ab,rb,force⟩ := f q ((full_below Z Y e ei ef).mpr hy)
    exact ⟨e r,e a,e b,(full_below Z Y e ei ef).mp hr,(ent _ _ _).mp ab,
      (ent _ _ _).mp rb,image_eq_force_l (ZF.modelsKP Z) Y.1 e ei ef force⟩
  · rintro ⟨hp,f⟩
    refine ⟨(image_member_l e ei ef).mp hp,?_⟩
    intro q hq
    obtain ⟨w,x,y,wq,xy,wy,force⟩ := f (e q) ((full_below Z Y e ei ef).mp hq)
    obtain ⟨u,_,rfl⟩ := (ef B w).mp wq.1
    obtain ⟨v,c,vc,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) Y.1 e ei ef xy
    exact ⟨u,v,c,(full_below Z Y e ei ef).mpr wq,vc,(ent _ _ _).mpr wy,
      (full_eq Z Y e ei ef acc hs (name_entry_l M ht vc).1).mpr force⟩

omit Z Y ei ef
variable {n : Nat} {S : M.Domain}

theorem name_push {ρ : Env M n} (names : ∀ t : Term n, Name_d M B (t.eval ρ))
    (hs : Name_d M B s) :
    ∀ t : Term (n+1), Name_d M B (t.eval (ρ.push s))
  | .bound i => Fin.cases hs (fun j => names (.bound j)) i
  | .free j => names (.free j)

include Z in
/-- A bounded universal can be checked on *one support*. If an
arbitrary name violates the implication, strengthen and replace it by
a representative from the support, retaining its negative forcing. -/
theorem support_forall (O : Cond_order_d M B R z)
    (ρ : Env M n) (names : ∀ u : Term n, Name_d M B (u.eval ρ))
    (t : Term n) (φ : Formula 1 (n+1)) (hS : Supp_d M B S) (ht : M.mem (t.eval ρ) S)
    (hp : M.mem p B) :
    Forces_d M B R z (Formula.forallMem t φ) ρ p ↔
      ∀ s, M.mem s S → Neg_d M B R z (fun q => Mem_force_d M B R z q s (t.eval ρ) ∧
        Neg_d M B R z (Forces_d M B R z φ (ρ.push s)) q) p := by
  simp only [Formula.forallMem,forces_all_l Z.1,forces_imp_l Z.1,
    forces_mem_l Z.1, Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  refine ⟨fun all s hs => all s ⟨S,hs,hS⟩,?_⟩
  rintro all s hs q hq ⟨mem,neg⟩
  have h := (forces_neg_l Z.1 φ (ρ.push s) q).mpr neg
  obtain ⟨r,rq,v,vs,m,f⟩ := bounded_witness_l O Z (.neg φ) ρ names ht hS hs mem h q
    (below_refl_l O hq.1 hq.2.1)
  exact all v vs r (below_trans_l O hp rq hq) ⟨m,(forces_neg_l Z.1 φ _ r).mp f⟩

include Z in
theorem support_exists (O : Cond_order_d M B R z)
    (ρ : Env M n) (names : ∀ u : Term n, Name_d M B (u.eval ρ))
    (t : Term n) (φ : Formula 1 (n+1)) (hS : Supp_d M B S) (ht : M.mem (t.eval ρ) S)
    (hp : M.mem p B) (hn : p ≠ z) :
    Forces_d M B R z (Formula.existsMem t φ) ρ p ↔
      Dense_d M B R z (fun q => ∃ s, M.mem s S ∧ Mem_force_d M B R z q s (t.eval ρ) ∧
        Forces_d M B R z φ (ρ.push s) q) p := by
  refine ⟨bounded_exists_l O Z φ ρ t names hS ht,?_⟩
  intro dense
  apply (forces_regular_l O Z _ _ names).2 p hp hn
  intro q hq
  obtain ⟨r,rq,s,hs,mem,f⟩ := dense q hq
  have name : Name_d M B s := ⟨S,hs,hS⟩
  refine ⟨r,rq,forces_exists_intro_l O Z.1 name
    (forces_regular_l O Z _ _ (name_push names name)).1 rq.1 ?_⟩
  apply (forces_conj_l _ _ _ r).mpr
  exact ⟨(forces_mem_l Z.1 _ _ _ _).mpr
    (by simpa only [Definitional.Term.eval_newest,Definitional.Term.eval_weaken] using mem),f⟩

/-- Coincidence at all nonzero conditions. -/
def SameForce (M : Structure) (N : Structure) (B z : M.Domain)
    (e : M.Domain → N.Domain) (P : M.Domain → Prop) (Q : N.Domain → Prop) : Prop :=
  ∀ p, M.mem p B → p ≠ z → (P p ↔ Q (e p))

variable {P A : M.Domain → Prop} {Q C : N.Domain → Prop}

theorem SameForce.both (x : SameForce M N B z e P Q) (y : SameForce M N B z e A C) :
    SameForce M N B z e (fun q => P q ∧ A q) (fun q => Q q ∧ C q) :=
  fun q b n => and_congr (x q b n) (y q b n)

include Z Y ei ef

theorem SameForce.negate (x : SameForce M N B z e P Q) :
    SameForce M N B z e (Neg_d M B R z P) (Neg_d N (e B) (e R) (e z) Q) := by
  intro p _ _
  constructor
  · intro h y hy
    obtain ⟨q,_,rfl⟩ := (ef B y).mp hy.1
    have hq := (full_below Z Y e ei ef).mpr hy
    exact fun f => h q hq ((x _ hq.1 hq.2.1).mpr f)
  · intro h q hq f
    exact h _ ((full_below Z Y e ei ef).mp hq) ((x _ hq.1 hq.2.1).mp f)

theorem SameForce.dense (x : SameForce M N B z e P Q) :
    SameForce M N B z e (Dense_d M B R z P) (Dense_d N (e B) (e R) (e z) Q) := by
  intro p _ _
  constructor
  · intro h y hy
    obtain ⟨q,_,rfl⟩ := (ef B y).mp hy.1
    obtain ⟨r,hr,f⟩ := h q ((full_below Z Y e ei ef).mpr hy)
    exact ⟨e r,(full_below Z Y e ei ef).mp hr,(x _ hr.1 hr.2.1).mp f⟩
  · intro h q hq
    obtain ⟨y,hy,f⟩ := h _ ((full_below Z Y e ei ef).mp hq)
    obtain ⟨r,_,rfl⟩ := (ef B y).mp hy.1
    have hr := (full_below Z Y e ei ef).mpr hy
    exact ⟨r,hr,(x _ hr.1 hr.2.1).mpr f⟩

theorem SameForce.impl (x : SameForce M N B z e P Q) (y : SameForce M N B z e A C) :
    SameForce M N B z e
      (Neg_d M B R z (fun q => P q ∧ Neg_d M B R z A q))
      (Neg_d N (e B) (e R) (e z) (fun q => Q q ∧ Neg_d N (e B) (e R) (e z) C q)) :=
  (x.both e (y.negate Z Y e ei ef)).negate Z Y e ei ef

omit Z Y ei in
theorem full_forall {P : M.Domain → M.Domain → Prop} {Q : N.Domain → N.Domain → Prop}
    (x : ∀ s, M.mem s S → SameForce M N B z e (P s) (Q (e s))) :
    SameForce M N B z e (fun q => ∀ s, M.mem s S → P s q)
      (fun q => ∀ s, N.mem s (e S) → Q s q) := by
  intro p hp hn
  constructor
  · intro h y hy
    obtain ⟨s,hs,rfl⟩ := (ef S y).mp hy
    exact (x s hs p hp hn).mp (h s hs)
  · intro h s hs
    exact (x s hs p hp hn).mpr (h (e s) ((ef S _).mpr ⟨s,hs,rfl⟩))

omit Z Y ei in
theorem full_exists {P : M.Domain → M.Domain → Prop} {Q : N.Domain → N.Domain → Prop}
    (x : ∀ s, M.mem s S → SameForce M N B z e (P s) (Q (e s))) :
    SameForce M N B z e (fun q => ∃ s, M.mem s S ∧ P s q)
      (fun q => ∃ s, N.mem s (e S) ∧ Q s q) := by
  intro p hp hn
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨e s,(ef S _).mpr ⟨s,hs,rfl⟩,(x s hs p hp hn).mp h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨s,hs,rfl⟩ := (ef S y).mp hy
    exact ⟨s,hs,(x s hs p hp hn).mpr h⟩

/-- A formula-level transport condition, with no restriction on the
free assignments beyond being names. -/
def ForceImage (M : Structure) (N : Structure) (B R z : M.Domain)
    (e : M.Domain → N.Domain) (φ : Formula 1 n) : Prop :=
  ∀ ρ : Env M n, (∀ t : Term n, Name_d M B (t.eval ρ)) →
    SameForce M N B z e (Forces_d M B R z φ ρ)
      (Forces_d N (e B) (e R) (e z) φ (image_env_l e ρ))

variable {φ ψ : Formula 1 n}

theorem ForceImage.neg (h : ForceImage M N B R z e φ) :
    ForceImage M N B R z e (.neg φ) := by
  intro ρ names p hp hn
  rw [forces_neg_l Z.1,forces_neg_l Y.1]
  exact (h ρ names).negate Z Y e ei ef (R:=R) p hp hn

omit Z Y ei ef in
theorem ForceImage.conj (h : ForceImage M N B R z e φ) (k : ForceImage M N B R z e ψ) :
    ForceImage M N B R z e (.conj φ ψ) := by
  intro ρ names p hp hn
  rw [forces_conj_l,forces_conj_l]
  exact and_congr (h ρ names p hp hn) (k ρ names p hp hn)

theorem ForceImage.imp (h : ForceImage M N B R z e φ) (k : ForceImage M N B R z e ψ) :
    ForceImage M N B R z e (.imp φ ψ) := by
  intro ρ names p hp hn
  rw [forces_imp_l Z.1,forces_imp_l Y.1]
  exact (h ρ names).impl Z Y e ei ef (R:=R) (k ρ names) p hp hn

theorem image_assign (ρ : Env M n) (names : ∀ t : Term n, Name_d M B (t.eval ρ)) :
    ∀ t : Term n, Name_d N (e B) (t.eval (image_env_l e ρ)) := by
  intro t
  rw [eval_image_env_l]
  exact full_name Z Y e ei ef (names t)

variable (wf : WellFounded M.mem)
include wf

theorem force_mem_image (s t : Term n) : ForceImage M N B R z e (.mem s t) := by
  intro ρ names p _ _
  rw [forces_mem_l Z.1,forces_mem_l Y.1,eval_image_env_l,eval_image_env_l]
  exact full_mem Z Y e ei ef (wf.apply _).transGen (names s) (names t)

variable (O : Cond_order_d M B R z) (O' : Cond_order_d N (e B) (e R) (e z))
include O O'

theorem ForceImage.all (t : Term n) {χ : Formula 1 (n+1)}
    (h : ForceImage M N B R z e χ) :
    ForceImage M N B R z e (Formula.forallMem t χ) := by
  intro ρ names p hp hn
  obtain ⟨S,ts,ss⟩ := names t
  have s' := (image_supp_l (ZF.modelsKP Z) Y.1 e ei ef).mp ss
  have t' : N.mem (t.eval (image_env_l e ρ)) (e S) := by
    rw [eval_image_env_l]
    exact (image_member_l e ei ef).mpr ts
  rw [support_forall Z O ρ names t χ ss ts hp,support_forall Y O' _
    (image_assign Z Y e ei ef ρ names) t χ s' t' ((image_member_l e ei ef).mpr hp)]
  simp only [eval_image_env_l]
  refine full_forall e ef ?_ p hp hn
  intro s hs
  have ns : Name_d M B s := ⟨S,hs,ss⟩
  have body := h (ρ.push s) (name_push names ns)
  rw [image_env_push_l] at body
  exact SameForce.impl Z Y e ei ef
    (fun _ _ _ => full_mem Z Y e ei ef (wf.apply s).transGen ns (names t)) body

theorem ForceImage.ex (t : Term n) {χ : Formula 1 (n+1)}
    (h : ForceImage M N B R z e χ) :
    ForceImage M N B R z e (Formula.existsMem t χ) := by
  intro ρ names p hp hn
  obtain ⟨S,ts,ss⟩ := names t
  have s' := (image_supp_l (ZF.modelsKP Z) Y.1 e ei ef).mp ss
  have t' : N.mem (t.eval (image_env_l e ρ)) (e S) := by
    rw [eval_image_env_l]
    exact (image_member_l e ei ef).mpr ts
  rw [support_exists Z O ρ names t χ ss ts hp hn,support_exists Y O' _
    (image_assign Z Y e ei ef ρ names) t χ s' t' ((image_member_l e ei ef).mpr hp) (fun eq => hn (ei eq))]
  simp only [eval_image_env_l]
  refine SameForce.dense Z Y e ei ef (full_exists e ef ?_) p hp hn
  intro s hs
  have ns : Name_d M B s := ⟨S,hs,ss⟩
  have body := h (ρ.push s) (name_push names ns)
  rw [image_env_push_l] at body
  exact SameForce.both e
    (fun _ _ _ => full_mem Z Y e ei ef (wf.apply s).transGen ns (names t)) body

/-- Δ₀ forcing is absolute between well-founded ground models and
their transitive copies, with the *same* forcing. The target may
contain arbitrarily many new names. This is not a comparison of two
different posets in a common model. -/
theorem bounded_force_image (h : φ.IsDelta0) : ForceImage M N B R z e φ := by
  induction h with
  | falsum =>
    intro ρ _ p _ _
    simp only [Forces_d,force_code_m,Code_d,Formula.satisfies_falsum_iff]
  | truth =>
    intro ρ _ p _ _
    simp only [Forces_d,force_code_m,Code_d,Formula.satisfies_truth_iff]
  | mem s t => exact force_mem_image Z Y e ei ef wf s t
  | atom k _ ts =>
    cases k with
    | extensionalEq =>
      intro ρ names p _ _
      simp only [Forces_d,force_code_m,code_eq_l M Z.1,code_eq_l N Y.1,eval_image_env_l]
      exact full_eq Z Y e ei ef (wf.apply _).transGen (names (ts 0)) (names (ts 1))
    | subset =>
      exact ForceImage.all Z Y e ei ef wf O O' (ts 0)
        (force_mem_image Z Y e ei ef wf .newest (ts 1).weaken)
  | neg _ h => exact h.neg Z Y e ei ef
  | conj _ _ h k => exact h.conj e k
  | imp _ _ h k => exact h.imp Z Y e ei ef k
  | disj _ _ h k => exact ((h.neg Z Y e ei ef).conj e (k.neg Z Y e ei ef)).neg Z Y e ei ef
  | iff _ _ h k => exact (h.imp Z Y e ei ef k).conj e (k.imp Z Y e ei ef h)
  | forallMem t _ h => exact h.all Z Y e ei ef wf O O' t
  | existsMem t _ h => exact h.ex Z Y e ei ef wf O O' t

/-- Downward transfer of a Π₁ forcing statement. After the failing
Π₂ witness has been given a name, this is all that is needed. -/
theorem all_bounded_force_down {χ : Formula 1 (n+1)} (delta : χ.IsDelta0)
    (ρ : Env M n) (names : ∀ t : Term n, Name_d M B (t.eval ρ))
    (hp : M.mem p B) (hn : p ≠ z)
    (f : Forces_d N (e B) (e R) (e z) (.forallE χ) (image_env_l e ρ) (e p)) :
    Forces_d M B R z (.forallE χ) ρ p := by
  apply (forces_all_l Z.1 χ ρ p).mpr
  intro s hs
  apply (bounded_force_image Z Y e ei ef wf O O' delta (ρ.push s)
    (name_push names hs) p hp hn).mpr
  rw [image_env_push_l]
  exact (forces_all_l Y.1 _ _ _).mp f _ (full_name Z Y e ei ef hs)

end UltimateL.Prelim
