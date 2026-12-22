import UltimateL_Intro_WadgeReduction

/-!
# Comparison of the Jensen domains

If B does not belong to L(A,ℝ), every relation on the reals in the
latter model is represented, in L(B,ℝ), by a real using one fixed
decoding scheme. This already puts A into L(B,ℝ), by taking the
diagonal of the square of A.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (Z : M.Models ZF) {w R A B S T F : M.Domain}

def param (s : Seed (M := M) A R S) : (relativeModel Z S).Domain :=
  ⟨A,s.contains_left Z⟩

def Cover (S : M.Domain) (t : Seed (M := M) B R T)
    (b : Basis (relativeModel Z T)) : Prop :=
  ∀ Q, La_d S Q → ∃ c, (relativeModel Z T).mem c (t.real Z) ∧
    ∀ y, (relativeModel Z T).mem y (t.real Z) →
      ∀ z, (relativeModel Z T).mem z (t.real Z) →
        (Rep b (t.real Z) (param Z t) c y z ↔ Rd_entry_d y.val z.val Q)

theorem cover_of_alternative (s : Seed (M := M) A R S) (t : Seed (M := M) B R T)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w F)
    (sub : M.MemberSubset B R)
    (alt : ∀ Q, La_d S Q → Alternative (M := M) R F B Q)
    (miss : ¬ La_d S B) :
    ∃ b : Basis (relativeModel Z T), b.Valid (la_model_zf_l T Z t.transitive) (t.real Z) ∧
      Cover Z S t b := by
  let L := la_model_zf_l S Z s.transitive
  let W := la_model_zf_l T Z t.transitive
  have j := la_inner_l Z s.transitive
  have k := la_inner_l Z t.transitive
  obtain ⟨_,r⟩ := reflect_reals Z L j (r := s.real Z) reals
  obtain ⟨_,u⟩ := reflect_reals Z W k (r := t.real Z) reals
  obtain ⟨a,ha⟩ := basis_exists L r
  obtain ⟨b,hb⟩ := basis_exists W u
  refine ⟨b,hb,fun Q hQ => ?_⟩
  obtain ⟨H,cl,⟨total,win⟩|⟨total,win⟩⟩ := alt Q hQ
  · exact forward_code Z W k (a := param Z t) hb reals finite cl total win
  · let q : (relativeModel Z S).Domain := ⟨Q,hQ⟩
    obtain ⟨a,eq⟩ := reverse_mem Z L j (q := q) ha reals finite sub cl total win
    exact (miss (eq ▸ a.property)).elim

theorem square (Z : M.Models ZF) {x Q : M.Domain}
    (p : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q A A) :
    Rd_entry_d x x Q ↔ M.mem x A := by
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨y,hy,z,_,hyz⟩ := (p q).mp h
    exact (kpair_injective_l M hyz hq).1 ▸ hy
  · intro hx
    obtain ⟨q,hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total x x
    exact ⟨q,hq,(p q).mpr ⟨x,hx,x,hx,hq⟩⟩

theorem Cover.param_mem (s : Seed (M := M) A R S) (t : Seed (M := M) B R T)
    {b} (cover : Cover Z S t b) (sub : M.MemberSubset A R) : La_d T A := by
  let L := la_model_zf_l S Z s.transitive
  let W := la_model_zf_l T Z t.transitive
  have j := la_inner_l Z s.transitive
  have k := la_inner_l Z t.transitive
  let I := kp_pair_l (ZF.modelsKP L)
  let a := param Z s
  obtainₛ Q,hQ := ⟪a × a⟫ using I
  have p : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q.val A A :=
    image_product_l (M := relativeModel Z S) (N := M) Subtype.val j.inj j.full hQ
  obtain ⟨c,_,law⟩ := cover _ Q.property
  let r := t.real Z
  let g := param Z t
  let v := b.w
  let D := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ a',ha := ⟪x ∈ r | Pull(v,D,U,V,E,d,r,g,c,x,x)⟫
  have eq : a'.val = A := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro hx
      obtain ⟨x',h,rfl⟩ := (k.full a' x).mp hx
      obtain ⟨hr,ok⟩ := (ha x').mp h
      exact (square Z p).mp ((law x' hr x' hr).mp ok)
    · intro hx
      obtain ⟨x',h,rfl⟩ := (k.full r x).mp (sub x hx)
      exact (ha x').mpr ⟨h,(law x' h x' h).mpr ((square Z p).mpr hx)⟩
  exact eq ▸ a'.property

include Z in
/-- Inclusion follows from a parameter in the target, via the
absoluteness of the transitive seed and of the individual Jensen levels. -/
theorem subsets (s : Seed (M := M) A R S) (t : Seed (M := M) B R T)
    (mem : La_d T A) : ∀ x, La_d S x → La_d T x := by
  let W := la_model_zf_l T Z t.transitive
  let a : (relativeModel Z T).Domain := ⟨A,mem⟩
  have k := la_inner_l Z t.transitive
  obtain ⟨U,hu⟩ := seed_exists W a (t.real Z)
  have eq := s.unique Z (hu.image Z W k)
  obtain ⟨f,_,comm⟩ := nested_jensen Z W k s.transitive U (fun _ => by rw [eq])
  intro x hx
  let y : (relativeModel Z S).Domain := ⟨x,hx⟩
  exact (show (f y).val = x from comm y) ▸ (f y).property

end UltimateL.Intro.Wadge
