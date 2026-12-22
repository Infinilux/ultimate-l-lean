import UltimateL_WoodinActualOrdinaryTail
import YesMetaZFC.Model.Forcing.Ground.FiniteSetImage

/-! Read a literal ordinary collapse in a native transitive submodel.
In particular arbitrary bounded collapse presentations captured in
the common rank can be split *inside that rank*. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {A : Structure.{u}} {M : Structure.{v}} (W : A.Models ZF) (Z : M.Models ZF) (k : FullMap A M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private theorem finite_function_rw {w K X p : A.Domain} (hw : A.IsOmega w) :
    Fn_d I w K X p ↔ Fn_d J (k.map w) (k.map K) (k.map X) (k.map p) := by
  have fin := image_finite_set_iff_l W Z k.map k.inj k.full (X:=p) hw
    (image_omega_kp_l k.map k.inj k.full W (ZF.modelsKP Z) hw)
  have entry a b := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a b p
  refine and_congr ⟨image_pfn_l (hN:=Z.1) (pairN:=KP.exists_pair (ZF.modelsKP Z)) k.map k.inj k.full,?_⟩ fin
  intro fn
  refine ⟨⟨?_,fun a b c ab ac => k.inj (fn.1.2 _ _ _ ((entry a b).mp ab) ((entry a c).mp ac))⟩,
    fun a b ab => ⟨k.mem.mp (fn.2 _ _ ((entry a b).mp ab)).1,k.mem.mp (fn.2 _ _ ((entry a b).mp ab)).2⟩⟩
  intro y hy
  obtain ⟨a,b,hp⟩ := fn.1.1 (k.map y) (k.mem.mpr hy)
  have typed := fn.2 a b ⟨k.map y,hp,k.mem.mpr hy⟩
  obtain ⟨a',_,rfl⟩ := (k.full K a).mp typed.1
  obtain ⟨b',_,rfl⟩ := (k.full X b).mp typed.2
  exact ⟨a',b',(image_kpair_iff_l (ZF.modelsKP W) Z.1 k.map k.inj k.full).mpr hp⟩

/-- No external absoluteness of finite sequences or arbitrary
Levy-values predicate is assumed; finiteness, entries and ordered
pair coordinates are all compared by the actual inclusion. -/
theorem ordinary_levy_read_down {w β K P U : A.Domain} (hw : A.IsOmega w)
    (large : Levy Z (k.map w) (k.map β) (k.map K) (k.map P) (k.map U)) : Levy W w β K P U := by
  obtain ⟨Q,q⟩ := ZF.exists_cartesianProduct W I β w
  have big := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) k.map k.inj k.full q
  have eq : Q = K := k.inj (Z.1.eq_of_same_members _ _ (fun z => (big z).trans (large.positions z).symm))
  subst Q
  refine ⟨q,fun p => ?_,fun p r => ?_⟩
  · have ent x y := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP W)) Z.1 x y p
    constructor
    · intro accepted
      obtain ⟨fn,vals⟩ := (large.conditions (k.map p)).mp (k.mem.mpr accepted)
      refine ⟨(finite_function_rw W Z k hw).mpr fn,fun x y xy => ?_⟩
      obtain ⟨a,ab,n,nw,code,ya⟩ := vals (k.map x) (k.map y) ((ent x y).mp xy)
      obtain ⟨a',aa,rfl⟩ := (k.full β a).mp ab
      obtain ⟨n',nn,rfl⟩ := (k.full w n).mp nw
      exact ⟨a',aa,n',nn,(image_kpair_iff_l (ZF.modelsKP W) Z.1 k.map k.inj k.full).mpr code,k.mem.mp ya⟩
    · rintro ⟨fn,vals⟩
      apply k.mem.mp
      apply (large.conditions (k.map p)).mpr
      refine ⟨(finite_function_rw W Z k hw).mp fn,fun x y xy => ?_⟩
      obtain ⟨a,b,ab,rfl,rfl⟩ := (image_entries_l k.map k.full fn.1.1.1 x y).mp xy
      obtain ⟨r,rb,n,nw,code,br⟩ := vals a b ab
      exact ⟨k.map r,k.mem.mpr rb,k.map n,k.mem.mpr nw,image_kpair_l k.map k.full code,k.mem.mpr br⟩
  · exact (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP W)) Z.1 p r U).trans
      ((large.order (k.map p) (k.map r)).trans
        (and_congr k.mem (and_congr k.mem (image_subset_iff_l k.map k.inj k.full))))

#print axioms ordinary_levy_read_down
end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
