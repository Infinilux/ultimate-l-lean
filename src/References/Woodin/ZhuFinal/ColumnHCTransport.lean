import ColumnMathiasHC
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
import YesMetaZFC.SetTheory.Collapse.RelationBounded
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u v
section RealCode
variable {D : Structure.{u}} {E : Structure.{v}}
  (ZD : D.Models ZF) (ZE : E.Models ZF) (i : FullMap D E)
include ZD ZE

private theorem kc_bit_image {f g b a z : D.Domain} :
    Kc_bit_d f g b a z ↔ Kc_bit_d (i.map f) (i.map g) (i.map b) (i.map a) (i.map z) := by
  let ρ : Env D 5 := ⟨fun k => [f,g,b,a,z].get k,fun _ => f⟩
  exact (kc_bit_sat_l ZD.1 ρ (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l i.map i.inj i.full (kc_bit_delta_l ..) ρ).trans
      (kc_bit_sat_l ZE.1 (image_env_l i.map ρ) (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

private theorem kc_edge_image {f g b a z : D.Domain} :
    Kc_edge_d f g b a z ↔ Kc_edge_d (i.map f) (i.map g) (i.map b) (i.map a) (i.map z) := by
  let ρ : Env D 5 := ⟨fun k => [f,g,b,a,z].get k,fun _ => f⟩
  exact (kc_edge_sat_l ZD.1 ρ (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l i.map i.inj i.full (kc_edge_delta_l ..) ρ).trans
      (kc_edge_sat_l ZE.1 (image_env_l i.map ρ) (.bound (0 : Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

private theorem wc_iso_image {S R Y F : D.Domain} (c : Wc_iso_d S R Y F) :
    Wc_iso_d (i.map S) (i.map R) (i.map Y) (i.map F) := by
  let ρ : Env D 4 := ⟨fun k => [S,R,Y,F].get k,fun _ => S⟩
  exact (wc_iso_sat_l ZE.1 (image_env_l i.map ρ) (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l i.map i.inj i.full (wc_iso_delta_l ..) ρ).mp
      ((wc_iso_sat_l ZD.1 ρ (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr c))

/-- A hereditarily countable object already exists in a transitive
ZF submodel containing one rooted real code for it. This consumes
fullness, not elementarity, and works without external well-foundedness. -/
theorem hc_pull_code {w o f g b : D.Domain} {C T F x : E.Domain}
    (hw : D.IsOmega w) (idx : Kc_index_d (kp_pair_l (ZF.modelsKP ZD)) w f g)
    (real : Fn0_d w w b)
    (c : Kc_iso_d (i.map w) (i.map o) (i.map f) (i.map g) (i.map b) C T F x) :
    ∃ y, Kh_counted_d w y ∧ i.map y = x := by
  obtain ⟨S,R,_,sub,read⟩ := kc_relation_decode_l ZD hw idx real
  have same : i.map S = C := ZE.1.eq_of_same_members _ _ (fun t => by
    constructor
    · intro ht
      obtain ⟨k,kS,rfl⟩ := (i.full S t).mp ht
      exact (c.2.1 _ (i.mem.mpr (sub k kS))).mpr
        ((kc_bit_image ZD ZE i).mp ((read.carrier k).mp kS))
    · intro ht
      obtain ⟨k,kw,rfl⟩ := (i.full w t).mp (c.1 t ht)
      exact i.mem.mpr ((read.carrier k).mpr ((kc_bit_image ZD ZE i).mpr
        ((c.2.1 _ (i.mem.mpr kw)).mp ht))))
  have entry := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZD)) ZE.1
  have edge {a d : E.Domain} (ha : E.mem a (i.map S)) (hd : E.mem d (i.map S)) :
      Rd_entry_d a d (i.map R) ↔ Kc_edge_d (i.map f) (i.map g) (i.map b) a d := by
    obtain ⟨a₀,_,rfl⟩ := (i.full S a).mp ha
    obtain ⟨d₀,_,rfl⟩ := (i.full S d).mp hd
    exact (entry a₀ d₀ R).symm.trans ((read.edges a₀ d₀).trans (kc_edge_image ZD ZE i))
  have top : Wc_iso_d (i.map S) (i.map R) T F := by
    subst C
    refine ⟨c.2.2.2.1,c.fn_l,c.2.2.2.2.2.1,c.2.2.2.2.2.2.1,?_⟩
    intro a ha d hd xa hxa xd hxd axa dxd
    exact (edge ha hd).trans (c.edge_l axa dxd)
  have wfE := top.well_founded_l (ZF.modelsKP ZE)
  have wfD : Wf_rel_d S R := by
    rintro A subA ⟨a,ha⟩
    have sub' : E.MemberSubset (i.map A) (i.map S) := by
      rintro t ht
      obtain ⟨k,hk,rfl⟩ := (i.full A t).mp ht
      exact i.mem.mpr (subA k hk)
    obtain ⟨t,ht,min⟩ := wfE (i.map A) sub' ⟨i.map a,i.mem.mpr ha⟩
    obtain ⟨u,hu,rfl⟩ := (i.full A t).mp ht
    exact ⟨u,hu,fun p hp pr => min (i.map p) (i.mem.mpr hp) ((entry p u R).mp pr)⟩
  have extE := top.extensional_l ZE.1
  have extD : Wc_ext_d S R := by
    intro a ha d hd agree
    apply i.inj
    apply extE (i.map a) (i.mem.mpr ha) (i.map d) (i.mem.mpr hd)
    intro t ht
    obtain ⟨k,hk,rfl⟩ := (i.full S t).mp ht
    exact (entry k a R).symm.trans ((agree k hk).trans (entry k d R))
  obtain ⟨Y,G,collapse⟩ := wc_iso_exists_l (ZF.modelsKP ZD) (ZF.separates_l ZD) wfD extD
  have root : D.mem o S := i.mem.mp (same.symm ▸ c.2.2.1)
  obtain ⟨y,hy,oy⟩ := collapse.function.2.1 o root
  have sameGraph := (wc_iso_image ZD ZE i collapse).graph_unique_l ZE top
  have imageRoot : Rd_entry_d (i.map o) (i.map y) F :=
    sameGraph ▸ (entry o y G).mp oy
  have eq : i.map y = x := (fn0_function_l (ZF.modelsKP ZE) top.function).1.2 _ _ _
    imageRoot c.root_l
  have code : Kc_iso_d w o f g b S Y G y := by
    refine ⟨sub,fun k _ => read.carrier k,root,collapse.transitive,collapse.function,
      collapse.onto,collapse.injective,oy,?_⟩
    intro a ha d hd xa hxa xd hxd axa dxd
    exact (read.edges a d).symm.trans (collapse.member a ha d hd xa hxa xd hxd axa dxd)
  exact ⟨y, ⟨Y,code.cover_kp_l (ZF.modelsKP ZD)⟩,eq⟩


end RealCode

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem kc_index_unique {w f g f' g' : M.Domain} (a : Kc_index_d J w f g) (b : Kc_index_d J w f' g') :
    f=f' ∧ g=g' := by
  have vals k (kw : M.mem k w) : ∃ i j,Rd_entry_d k i f ∧ Rd_entry_d k j g ∧
      Rd_entry_d k i f' ∧ Rd_entry_d k j g' := by
    obtain ⟨i,iw,ki⟩ := a.fst.2.1 k kw
    obtain ⟨j,jw,kj⟩ := a.snd.2.1 k kw
    have code := (a.read k i j).mp ⟨ki,kj⟩
    exact ⟨i,j,ki,kj,((b.read k i j).mpr code).1,((b.read k i j).mpr code).2⟩
  have uq {x y : M.Domain} (u : Fn0_d w w x) (v : Fn0_d w w y)
      (same : ∀ k,M.mem k w → ∃ i,Rd_entry_d k i x ∧ Rd_entry_d k i y) : x=y := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pp
      obtain ⟨k,kw,i,iw,pi⟩ := u.1 p pp
      obtain ⟨j,kj,kj'⟩ := same k kw
      have eq := (fn0_function_l K u).1.2 k i j ⟨p,pi,pp⟩ kj
      subst j
      obtain ⟨q,qp,qy⟩ := kj'
      exact kpair_unique_l M Z.1 pi qp ▸ qy
    · intro pp
      obtain ⟨k,kw,i,iw,pi⟩ := v.1 p pp
      obtain ⟨j,kj,kj'⟩ := same k kw
      have eq := (fn0_function_l K v).1.2 k i j ⟨p,pi,pp⟩ kj'
      subst j
      obtain ⟨q,qp,qx⟩ := kj
      exact kpair_unique_l M Z.1 pi qp ▸ qx
  exact ⟨uq a.fst b.fst (fun k kw=>by obtain ⟨i,j,ki,kj,ki',kj'⟩:=vals k kw; exact ⟨i,ki,ki'⟩),
    uq a.snd b.snd (fun k kw=>by obtain ⟨i,j,ki,kj,ki',kj'⟩:=vals k kw; exact ⟨j,kj,kj'⟩)⟩

#print axioms hc_pull_code
#print axioms kc_index_unique
end UltimateL.RouteCol
