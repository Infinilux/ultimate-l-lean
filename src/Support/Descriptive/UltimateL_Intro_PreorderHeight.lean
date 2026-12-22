import UltimateL_Intro_WadgeCover

/-!
# Uniqueness of the ordinal presented by a code

Two surjections induce the same strict comparison on the domain only
if the ordinal targets (and the surjections) coincide. We use foundation
inside a possibly ill-founded model; external ordinal induction is not
available.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

set_predicate Below / below_m (f y z) in M :=
  ⟪∃ i j, rd_entry0_sat_l(y,i,f) ∧ rd_entry0_sat_l(z,j,f) ∧ i ∈ j⟫

set_predicate Height / height_m (w T U V E d R B c α) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(α) ∧
    ∃ f, fn0_sat_l(R,α,f) ∧ (∀ a ∈ α, ∃ x ∈ R, rd_entry0_sat_l(x,a,f)) ∧
      ∀ y ∈ R, ∀ z ∈ R, Pull(w,T,U,V,E,d,R,B,c,y,z) ↔ Below(f,y,z)⟫

def Presents (b : Basis M) (R B c α : M.Domain) : Prop :=
  Height (M := M) b.w b.T b.U b.V b.E b.d R B c α

variable (Z : M.Models ZF) {b : Basis M} {R B c α β f g x y i j : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem below_iff (fn : M.IsSetFunctionFromTo I f R α)
    (a : Rd_entry_d x i f) (d : Rd_entry_d y j f) :
    Below (M := M) f x y ↔ M.mem i j := by
  refine ⟨?_,fun h => ⟨i,j,a,d,h⟩⟩
  rintro ⟨i',j',a',d',lt⟩
  obtain rfl := fn.1.2 x i i' a a'
  obtain rfl := fn.1.2 y j j' d d'
  exact lt

theorem determined (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (fn : M.IsSetFunctionFromTo I f R α) (gn : M.IsSetFunctionFromTo I g R β)
    (sf : M.IsSetSurjectiveOnto I f R α) (sg : M.IsSetSurjectiveOnto I g R β)
    (same : ∀ x, M.mem x R → ∀ y, M.mem y R → (Below (M := M) f x y ↔ Below (M := M) g x y)) :
    ∀ x, M.mem x R → ∀ i j, Rd_entry_d x i f → Rd_entry_d x j g → i = j := by
  obtainₛ D,law := ⟪i ∈ α | ∃ x ∈ R, ∃ j ∈ β, rd_entry0_sat_l(x,i,f) ∧
    rd_entry0_sat_l(x,j,g) ∧ ¬(i = j)⟫
  intro r hr a d ra rd
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨a,(law a).mpr ⟨fn.output_mem_of_pairMember ra,r,hr,d,gn.output_mem_of_pairMember rd,ra,rd,ne⟩⟩
  obtain ⟨ai,x,hx,j,bj,xi,xj,ij⟩ := (law i).mp hi
  have equal {y k l} (hy : M.mem y R) (yk : Rd_entry_d y k f)
      (yl : Rd_entry_d y l g) (ki : M.mem k i) : k = l := by
    apply Classical.byContradiction
    intro kl
    exact min k ((law k).mpr ⟨fn.output_mem_of_pairMember yk,y,hy,
      l,gn.output_mem_of_pairMember yl,yk,yl,kl⟩) ki
  apply ij
  apply Z.1.eq_of_same_members
  intro k
  constructor
  · intro ki
    obtain ⟨y,hy,yk⟩ := sf _ (oa.transitive i ai k ki)
    obtain ⟨l,_,yl⟩ := gn.2.2 _ hy
    obtain rfl := equal hy yk yl ki
    exact (below_iff Z gn yl xj).mp ((same _ hy _ hx).mp ((below_iff Z fn yk xi).mpr ki))
  · intro kj
    obtain ⟨y,hy,yk⟩ := sg _ (ob.transitive j bj k kj)
    obtain ⟨l,_,yl⟩ := fn.2.2 _ hy
    have li := (below_iff Z fn yl xi).mp ((same _ hy _ hx).mpr ((below_iff Z gn yk xj).mpr kj))
    exact equal hy yl yk li ▸ li

include Z in
theorem Presents.unique (a : Presents b R B c α) (d : Presents b R B c β) : α = β := by
  obtain ⟨oa,f,hf,sf,cf⟩ := a
  obtain ⟨ob,g,hg,sg,cg⟩ := d
  have fn := fn0_function_l (ZF.modelsKP Z) hf
  have gn := fn0_function_l (ZF.modelsKP Z) hg
  have eq := determined Z oa ob fn gn sf sg
    (fun x hx y hy => (cf x hx y hy).symm.trans (cg x hx y hy))
  apply Z.1.eq_of_same_members
  intro i
  constructor
  · intro hi
    obtain ⟨x,hx,xi⟩ := sf i hi
    obtain ⟨j,hj,xj⟩ := hg.2.1 x hx
    exact (eq x hx i j xi xj).symm ▸ hj
  · intro hi
    obtain ⟨x,hx,xi⟩ := sg i hi
    obtain ⟨j,hj,xj⟩ := hf.2.1 x hx
    exact (eq x hx j i xj xi) ▸ hj

end UltimateL.Intro.Wadge
