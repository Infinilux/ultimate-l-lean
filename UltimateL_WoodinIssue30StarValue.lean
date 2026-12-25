import UltimateL_WoodinIssue30NameSymmetry
import UltimateL_WoodinProductLevyRStar
/-!
# The symmetric name evaluates to standard R*

The union at cardinal cuts is exactly the union over *all* bounded cuts
since birth is preserved by genuine initial inclusions. No assumption on
the cofinality of the limit is used.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}

open ProductLevy
variable {o r s : M.Domain}
variable {G : M.Domain → Prop}

def CofinalCardinals (δ : M.Domain) :=
  ∀ α, M.mem α δ → ∃ κ, M.mem κ δ ∧ M.IsCardinal I κ ∧ M.mem α κ

theorem generic_empty (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (empty : ∀ x, ¬ M.mem x o) (gen : Generic_d M P R P G) : G o := by
  have ho := empty_mem Z L hw empty
  obtain ⟨p,hp⟩ := gen.inhabited
  exact gen.upward p o hp ho ((L.order p o).mpr ⟨(gen.proper p hp).1,ho,
    fun i hi => (empty i hi).elim⟩)

theorem StarName.value (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (od : M.IsOrdinal δ) (cof : CofinalCardinals C δ)
    (empty : ∀ x, ¬ M.mem x o) (star : StarName Z w o δ P r)
    (gen : Generic_d M P R P G) :
    ∃ X : (extension_l M Z P R P G).Domain, Qval_d M P R P G r X ∧
      ∀ x, (extension_l M Z P R P G).mem x X ↔ StandardRStar Z w δ P R G x := by
  let D := extension_l M Z P R P G
  have O := Levy.poset Z L
  obtain ⟨X,value⟩ := name_value_l (R := R) (z := P) (U := G) star.1
  refine ⟨X,value,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨τ,p,⟨v,pair,vr⟩,hp,τx⟩ := (qval_mem_l O Z gen value).mp hx
    obtain ⟨κ,kd,_,s,⟨A,B,S,st,_,_,_,_,data⟩,vs⟩ := (star.2 v).mp vr
    have low := (as_standard Z).mp st
    obtain ⟨small,e,keep⟩ := levy_step C low L (od.mem kd) (od.transitive _ kd) hw gen
    obtain ⟨j,ground,Y,sy,reals⟩ := data.value_l Z (Levy.poset Z low) small
      (generic_empty C low hw empty small)
    obtain ⟨y,hy,eq⟩ := (keep.full Y x).mp ((qval_mem_l O Z gen
      (keep.values Y s sy)).mpr ⟨τ,p,⟨v,pair,vs⟩,hp,τx⟩)
    obtain ⟨u,_,uy⟩ := value_name_l y
    exact ⟨κ,A,B,S,kd,low,small,u,y,j w,uy,eq ▸ keep.values y u uy,ground w,
      (reals y).mp hy⟩
  · rintro ⟨α,A₀,B₀,S₀,ad,lo,_,born⟩
    obtain ⟨κ,kd,card,ak⟩ := cof α ad
    obtain ⟨s,A,B,S,st,rel,d,t,W,data⟩ := piece_exists Z hw empty κ
    have low := (as_standard Z).mp st
    obtain ⟨small,e,keep⟩ := levy_step C low L (od.mem kd) (od.transitive _ kd) hw gen
    obtain ⟨τ,y,ν,τy,τx,gν,fy⟩ := raise_born C lo low (od.mem ad)
      (card.1.transitive _ ak) hw small born
    obtain ⟨j,ground,Y,sy,reals⟩ := data.value_l Z (Levy.poset Z low) small
      (generic_empty C low hw empty small)
    have eqω := gν.unique_l (Levy.poset Z low) Z small (ground w)
    have xY : D.mem x (e Y) := qval_unique_l (keep.values y τ τy) τx ▸
      (keep.full Y (e y)).mpr ⟨y,(reals y).mpr (eqω ▸ fy),rfl⟩
    obtain ⟨u,p,⟨v,pair,vs⟩,hp,ux⟩ := (qval_mem_l O Z gen (keep.values Y s sy)).mp xY
    exact (qval_mem_l O Z gen value).mpr ⟨u,p,⟨v,pair,
      (star.2 v).mpr ⟨κ,kd,card,s,⟨A,B,S,st,rel,d,t,W,data⟩,vs⟩⟩,hp,ux⟩

#print axioms StarName.value
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
