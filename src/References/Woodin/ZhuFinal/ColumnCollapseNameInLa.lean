import ColumnCollapseFilterRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

include W Z in
theorem vp_la_image {S x : N.Domain} (h : La_d S x) : La_d (e.map S) (e.map x) := by
  obtain ⟨α,V,lev,xV⟩ := h
  have oa := (image_ordinal_kp_iff_l e.map e.inj e.full K K').mp lev.1
  exact ⟨e.map α,e.map V,⟨oa,ja_value_image_l e.map e.inj e.full lev.2⟩,e.mem.mpr xV⟩

variable {S : M.Domain} (st : M.TransitiveSet S)
local_alias "L" => relativeModel Z S
local_alias "ZL" => la_model_zf_l S Z st

include Z st in
/-- A relative inner ZF model containing the old forcing set and its
union function contains the exact original generic filter. -/
theorem vp_generic_filter_in_la {P g H : M.Domain}
    (pL : La_d S P) (gL : La_d S g)
    (law : ∀p,M.mem p H↔M.mem p P∧M.MemberSubset p g) : La_d S H := by
  let p : L.Domain := ⟨P,pL⟩
  let v : L.Domain := ⟨g,gL⟩
  let φ : UnarySchema 1 := ⟨closedₛ Formula.subset .newest (.bound 1)⟩
  let ρ : Env L 1 := ⟨fun _=>v,fun _=>v⟩
  obtain ⟨h,read⟩ := ZF.separation_exists_d ZL φ ρ p
  have hr (q : L.Domain) : L.mem q h↔L.mem q p∧L.MemberSubset q v := by
    simp only [read,φ,ρ,schema_eval,Formula.satisfies_subset_iff]
    rfl
  let i : FullMap L M := ⟨Subtype.val,(la_inner_l Z st).inj,(la_inner_l Z st).full⟩
  have eq : h.val=H := Z.1.eq_of_same_members h.val H fun q=>by
    constructor
    · intro qh
      obtain ⟨a,ah,rfl⟩ := (i.full h q).mp qh
      exact (law a.val).mpr ⟨(hr a).mp ah |>.1,
        (image_subset_iff_l i.map i.inj i.full).mpr ((hr a).mp ah).2⟩
    · intro qh
      obtain ⟨qp,sub⟩ := (law q).mp qh
      obtain ⟨a,ap,rfl⟩ := (i.full p q).mp qp
      exact i.mem.mpr ((hr a).mpr ⟨ap,(image_subset_iff_l i.map i.inj i.full).mp sub⟩)
  exact eq ▸ h.property

include Z st in
/-- Actual supported valuations are closed under membership in the
same relative ZF model. This uses actual set-recursion, not external
well-foundedness of the ground forcing name. -/
theorem vp_nv_value_in_la {H T R V F t y : M.Domain}
    (hL : La_d S H) (tL : La_d S T) (xL : La_d S t)
    (tx : M.mem t T) (edges : Nv_edges_d H T R) (ev : Wc_map_d T R V F)
    (ty : Rd_entry_d t y F) : La_d S y := by
  let h : L.Domain := ⟨H,hL⟩
  let T' : L.Domain := ⟨T,tL⟩
  let t' : L.Domain := ⟨t,xL⟩
  let i : FullMap L M := ⟨Subtype.val,(la_inner_l Z st).inj,(la_inner_l Z st).full⟩
  obtain ⟨R',V',F',edges',ev'⟩ := nv_eval_exists_l ZL h T'
  obtain ⟨u,_,tu⟩ := ev'.function.2.1 t' tx
  have img := nv_eval_image_l ZL Z i.map i.inj i.full edges' ev'
  have eqR : i.map R'=R := by
    apply Z.1.eq_of_same_members
    intro q
    constructor
    · intro qr
      obtain ⟨a,b,ab⟩ := img.1.pairs q qr
      have ae := (img.1.read a b).mp ⟨q,ab,qr⟩
      obtain ⟨p,pc,pr⟩ := (edges.read a b).mpr ae
      exact kpair_unique_l M Z.1 pc ab ▸ pr
    · intro qr
      obtain ⟨a,b,ab⟩ := edges.pairs q qr
      have ae := (edges.read a b).mp ⟨q,ab,qr⟩
      obtain ⟨p,pc,pr⟩ := (img.1.read a b).mpr ae
      exact kpair_unique_l M Z.1 pc ab ▸ pr
  have sameF := (eqR ▸ img.2).graph_unique_l Z ev
  have htu : Rd_entry_d t u.val F := sameF ▸
    (image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZL)) Z.1 ..).mp tu
  have eq := (fn0_function_l K' ev.function).1.2 t u.val y htu ty
  exact eq ▸ u.property

#print axioms vp_la_image
#print axioms vp_generic_filter_in_la
#print axioms vp_nv_value_in_la
end UltimateL.RouteCol

