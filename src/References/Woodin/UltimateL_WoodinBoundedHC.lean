import UltimateL_BoundedLevyRows
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! The underlying HC domain in Steel's Lemma 6.3 is the union of
the actual bounded ordinary Lévy stages. The equality concerns the
same object via the stage's full map, not just an isomorphic copy.
No projective absoluteness or predicate elementarity is used. -/

namespace UltimateL.Sealing.Levy.CheckedRows
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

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
private theorem hc_pull_code {w o f g b : D.Domain} {C T F x : E.Domain}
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

section Collapse
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} (high : Levy Z w δ K P U)
  {G : M.Domain → Prop} (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))
include high gen ground

/-- The exact HC domain of the ordinary collapse is the union of the HC
domains of its actual initial extensions. When applied to a larger
collapse, the chosen stage is bounded below the inaccessible height and
the resulting object is equal in the larger quotient. -/
theorem hc_union_at_inaccessible (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (x : (E).Domain) : Kh_counted_d (e.map w) x ↔
    ∃ α, M.mem α δ ∧ ∃ K₀ P₀ U₀, Levy Z w α K₀ P₀ U₀ ∧
      let H := fun p => M.mem p P₀ ∧ G p
      let D := extension_l M Z P₀ U₀ P₀ H
      Generic_d M P₀ U₀ P₀ H ∧
      ∃ (j : FullMap M D) (i : FullMap D E),
        (∀ a, Gval_d M P₀ U₀ P₀ H a (j.map a)) ∧
        (∀ a, i.map (j.map a) = e.map a) ∧
        ∃ y, Kh_counted_d (j.map w) y ∧ i.map y = x := by
  let ZE := preserves_zf_l (Levy.poset Z high) Z gen
  constructor
  · rintro ⟨T,h,hc⟩
    obtain ⟨o,_,ow⟩ := hw.1.1
    obtain ⟨f,g,idx⟩ := kc_index_exists_l Z hw
    obtain ⟨u,hu⟩ := ZF.exists_omega ZE
    have hwE : E.IsOmega (e.map w) := by
      exact (KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP ZE) e.map e.inj e.full hw hu).symm ▸ hu
    have idxE := Kc_index_d.image_l Z ZE e.map e.inj e.full hw idx
    obtain ⟨b,S,F,br,code⟩ := kc_object_encode_l ZE hwE (e.mem.mpr ow) idxE hc
    obtain ⟨α,aδ,K₀,P₀,U₀,low,gl,j,i,jg,sq,τ,b₀,_,_,b₀r,eq⟩ :=
      capture_at_inaccessible C high gen e ground hw wδ reg sl br.1
    let ZD := preserves_zf_l (Levy.poset Z low) Z gl
    obtain ⟨v,hv⟩ := ZF.exists_omega ZD
    have hwD : (extension_l M Z P₀ U₀ P₀ _).IsOmega (j.map w) := by
      exact (KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP ZD) j.map j.inj j.full hw hv).symm ▸ hv
    have idxD := Kc_index_d.image_l Z ZD j.map j.inj j.full hw idx
    have code' : Kc_iso_d (i.map (j.map w)) (i.map (j.map o)) (i.map (j.map f))
        (i.map (j.map g)) (i.map b₀) S T F x := by
      simpa only [sq,eq] using code
    obtain ⟨y,counted,val⟩ := hc_pull_code ZD ZE i hwD idxD b₀r code'
    exact ⟨α,aδ,K₀,P₀,U₀,low,gl,j,i,jg,sq,y,counted,val⟩
  · rintro ⟨α,aδ,K₀,P₀,U₀,low,gl,j,i,jg,sq,y,⟨T,h,c⟩,rfl⟩
    let ZD := preserves_zf_l (Levy.poset Z low) Z gl
    let ρ : Env (extension_l M Z P₀ U₀ P₀ _) 4 := ⟨fun k => [j.map w,T,h,y].get k,fun _ => T⟩
    have moved : Kc_cover_d (i.map (j.map w)) (i.map T) (i.map h) (i.map y) :=
      (kc_cover_sat_l ZE.1 (image_env_l i.map ρ) (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp
        ((delta0_image_l i.map i.inj i.full (kc_cover_delta_l ..) ρ).mp
          ((kc_cover_sat_l ZD.1 ρ (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr c))
    exact ⟨i.map T,i.map h,sq w ▸ moved⟩

#print axioms hc_union_at_inaccessible
end Collapse
end UltimateL.Sealing.Levy.CheckedRows
