import UltimateL_WoodinIssue30AtomicReflection
/-!
# Issue 30: the same-filter square, with no external well-foundedness

Pull a generic on the image order back to the source. The induced
map of the actual name quotients is injective, full on members, and
commutes with every ground check. It need not be elementary.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
  {P R z : M.Domain} (O : Cond_order_d M P R z)
  {G : N.Domain → Prop} (gen : Generic_d N (k.map P) (k.map R) (k.map z) G)
local notation "L" => extension_l M Z P R z (G ∘ k.map)
local notation "E" => extension_l N ZN (k.map P) (k.map R) (k.map z) G

include Z ZN in
theorem issue30_name_up {s : M.Domain} (hs : Name_d M P s) : Name_d N (k.map P) (k.map s) := by
  obtain ⟨S,ss,supp⟩ := hs
  exact ⟨k.map S,k.mem.mpr ss,(image_supp_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full).mp supp⟩

include O gen in
theorem issue30_lift_equal {s t : M.Domain} {x y : (L).Domain} {u v : (E).Domain}
    (sx : Qval_d M P R z (G ∘ k.map) s x) (ty : Qval_d M P R z (G ∘ k.map) t y)
    (su : Qval_d N (k.map P) (k.map R) (k.map z) G (k.map s) u)
    (tv : Qval_d N (k.map P) (k.map R) (k.map z) G (k.map t) v) :
    x = y ↔ u = v := by
  have low := gen.ground_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  have ord := image_cond_order_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full O
  have eq := @issue30_atomic_iff M Z N ZN k P R z
  have a := qval_name_l sx
  have b := qval_name_l ty
  apply (qval_eq_l O Z low sx ty).symm.trans
  refine Iff.trans ?_ (qval_eq_l ord ZN gen su tv)
  constructor
  · rintro ⟨p,gp,hp⟩
    exact ⟨k.map p,gp,(eq a b).mp hp⟩
  · rintro ⟨q,gq,hq⟩
    obtain ⟨p,_,rfl⟩ := (k.full P _).mp hq.1
    exact ⟨p,gq,(eq a b).mpr hq⟩

include O gen in
theorem issue30_same_square :
    ∃ j : FullMap L E,
      (∀ t x, Qval_d M P R z (G ∘ k.map) t x →
        Qval_d N (k.map P) (k.map R) (k.map z) G (k.map t) (j.map x)) ∧
      ∀ a x, Gval_d M P R z (G ∘ k.map) a x →
        Gval_d N (k.map P) (k.map R) (k.map z) G (k.map a) (j.map x) := by
  have low := gen.ground_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  have ord := image_cond_order_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full O
  have existence (x : (L).Domain) : ∃ y : (E).Domain, ∃ s,
      Qval_d M P R z (G ∘ k.map) s x ∧
      Qval_d N (k.map P) (k.map R) (k.map z) G (k.map s) y := by
    obtain ⟨s,hs,sx⟩ := value_name_l x
    obtain ⟨y,sy⟩ := name_value_l (R:=k.map R) (z:=k.map z) (U:=G)
      (issue30_name_up Z ZN k hs)
    exact ⟨y,s,sx,sy⟩
  let j (x : (L).Domain) := Classical.choose (existence x)
  have hits t (x : (L).Domain) (tx : Qval_d M P R z (G ∘ k.map) t x) :
      Qval_d N (k.map P) (k.map R) (k.map z) G (k.map t) (j x) := by
    obtain ⟨s,sx,sy⟩ := Classical.choose_spec (existence x)
    obtain ⟨v,tv⟩ := name_value_l (R:=k.map R) (z:=k.map z) (U:=G)
      (issue30_name_up Z ZN k (qval_name_l tx))
    have eq : v = j x := (issue30_lift_equal Z ZN k O gen tx sx tv sy).mp rfl
    exact eq ▸ tv
  have inj : Function.Injective j := by
    intro x y eq
    obtain ⟨s,_,sx⟩ := value_name_l x
    obtain ⟨t,_,ty⟩ := value_name_l y
    exact (issue30_lift_equal Z ZN k O gen sx ty (hits _ _ sx) (hits _ _ ty)).mpr eq
  have full (x : (L).Domain) (y : (E).Domain) : (E).mem y (j x) ↔
      ∃ a, (L).mem a x ∧ j a = y := by
    obtain ⟨s,ns,sx⟩ := value_name_l x
    apply (qval_mem_l ord ZN gen (hits _ _ sx)).trans
    constructor
    · rintro ⟨u,b,ub,gb,uy⟩
      obtain ⟨t,p,tp,rfl,rfl⟩ :=
        image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full ub
      obtain ⟨a,ta⟩ := name_value_l (R:=R) (z:=z) (U:=G ∘ k.map) (name_entry_l M ns tp).1
      exact ⟨a,(qval_mem_l O Z low sx).mpr ⟨t,p,tp,gb,ta⟩,qval_unique_l (hits _ _ ta) uy⟩
    · rintro ⟨a,ax,rfl⟩
      obtain ⟨t,p,tp,gp,ta⟩ := (qval_mem_l O Z low sx).mp ax
      exact ⟨k.map t,k.map p,(image_entry_iff_l k.map k.inj k.full
        (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp tp,gp,hits _ _ ta⟩
  refine ⟨⟨j,inj,full⟩,hits,?_⟩
  rintro a x ⟨p,t,gp,check,tx⟩
  exact ⟨k.map p,k.map t,gp,image_check_l k.map k.inj k.full
    (ZF.modelsKP Z) ZN.1 check,hits t x tx⟩

#print axioms issue30_lift_equal
#print axioms issue30_same_square
end UltimateL.Intro.WeakCollapse
