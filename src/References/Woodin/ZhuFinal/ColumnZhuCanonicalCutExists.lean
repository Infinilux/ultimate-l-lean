import ColumnZhuCanonicalCut
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

include Z in
theorem vp_canonical_cut_exists {w R θ o S P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x) :
    ∃ D U B F V X Q L δ f Good,
      VpCanonicalCut Z R S D U B F V X Q L δ f ∧ M.mem δ θ ∧
      VpCutGraph Z S D B F ∧
      M.mem Good U ∧ (∀ d a,M.mem d Good → Rd_entry_d d a F →
        ∃ e,M.IsSetFunctionFromTo J e w a ∧ M.IsSetSurjectiveOnto J e w a) := by
  obtain ⟨G,sub,pos,col⟩ := strong_columns_positive Z real ad dc empty sord pord no
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨U,law⟩ := relative_martin_exists Z R S D
  obtain ⟨F,B₀,cut₀⟩ := vp_relative_cut_graph Z (S:=S) (D:=D)
  obtain ⟨B,br⟩ := ZF.exists_range_of_setFunction Z J cut₀.1.1 cut₀.1.2.1
  have cut : VpCutGraph Z S D B F := ⟨⟨cut₀.1.1,cut₀.1.2.1,fun d dd=>by
    obtain ⟨a,_,da⟩ := cut₀.1.2.2 d dd
    exact ⟨a,(br a).mpr ⟨d,da⟩,da⟩⟩,cut₀.2⟩
  have loc x (xG : M.mem x G) := vp_relative_cut_enumerable Z real (sub x xG) space cut
    (fun d degree=>strong_column_degree_factor Z real (sub x xG) degree (col x xG))
  obtain ⟨V,X,Q,L,δ,range,secs,quo,orderLaw,well,otp,δθ⟩ := relative_ordinal_ultraproduct_bound_range Z
    real ad dc theta space law pord cut.1
    (fun d a da=>(vp_relative_cut_ordinal Z cut da).1)
    (fun d a da=>(vp_relative_cut_ordinal Z cut da).2)
    sub pos loc
  have ultra := relative_martin_maximal Z real ad space law
  obtain ⟨Good,gu,lawG⟩ := vp_positive_degrees_large Z space law ultra sub pos
  obtain ⟨f,fc,fr⟩ := otp
  refine ⟨D,U,B,F,V,X,Q,L,δ,f,Good,⟨space,law,cut.1,fun a=>(br a).trans
    ⟨fun ⟨d,da⟩=>⟨d,cut.1.input_mem_of_pairMember da,da⟩,fun ⟨d,_,da⟩=>⟨d,da⟩⟩,
    vp_canonical_cut_graph Z cut,range,secs,quo,orderLaw,well,fc,fr⟩,δθ,cut,gu,fun d a dg da=>?_⟩
  obtain ⟨x,xG,degree⟩ := (lawG d).mp dg
  obtain ⟨e,er⟩ := loc x xG
  obtain ⟨le,d',a',deg',da',ef,eo⟩ := er
  have eqd := (relative_degree_eq Z (sub x xG) (sub x xG) degree deg').mpr
    ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩
  subst d'
  have eq := cut.1.1.2 d a' a da' da
  subst a'
  exact ⟨e,ef,eo⟩

include Z in
theorem vp_canonical_cut_unique {R S D U B F V X Q L δ f D' U' B' F' V' X' Q' L' δ' f' : M.Domain}
    (h : VpCanonicalCut Z R S D U B F V X Q L δ f)
    (h' : VpCanonicalCut Z R S D' U' B' F' V' X' Q' L' δ' f') :
    D=D' ∧ U=U' ∧ B=B' ∧ F=F' ∧ V=V' ∧ X=X' ∧ Q=Q' ∧ L=L' ∧ δ=δ' ∧ f=f' := by
  obtain ⟨sp,law,ff,br,read,vr,xr,qr,lr,well,fc,fr⟩ := h
  obtain ⟨sp',law',ff',br',read',vr',xr',qr',lr',well',fc',fr'⟩ := h'
  have eD := Z.1.eq_of_same_members D D' fun d=>(sp d).trans (sp' d).symm
  subst D'
  have eU := Z.1.eq_of_same_members U U' fun d=>(law d).trans (law' d).symm
  subst U'
  have eF : F=F' := by
    apply ff.1.1.eq_of_pairMember_iff Z.1 ff'.1.1
    intro d a
    exact ⟨fun da=>(read' d (ff.input_mem_of_pairMember da) a).mpr ((read d (ff.input_mem_of_pairMember da) a).mp da),
      fun da=>(read d (ff'.input_mem_of_pairMember da) a).mpr ((read' d (ff'.input_mem_of_pairMember da) a).mp da)⟩
  subst F'
  have eB := Z.1.eq_of_same_members B B' fun a=>(br a).trans (br' a).symm
  subst B'
  have eV := Z.1.eq_of_same_members V V' fun v=>(vr v).trans (vr' v).symm
  subst V'
  have eX := Z.1.eq_of_same_members X X' fun g=>(xr g).trans (xr' g).symm
  subst X'
  have eQ := Z.1.eq_of_same_members Q Q' fun q=>(qr q).trans (qr' q).symm
  subst Q'
  have eL := well.linear.1.eq_of_pairMember_iff Z.1 well'.linear.1 fun q r=>(lr q r).trans (lr' q r).symm
  subst L'
  obtain ⟨d,_,unique⟩ := ZF.wellOrderType_existsUnique Z J well
  have eδ := (unique δ ⟨f,fc,fr⟩).trans (unique δ' ⟨f',fc',fr'⟩).symm
  subst δ'
  have same := fc.eq_of_collapseValue_unique Z J well fc' (fun q qq a b ha hb=>by
    obtain ⟨v,_,uniq⟩ := ZF.wellOrderCollapseValue_existsUnique Z J well q qq
    exact (uniq a ha).trans (uniq b hb).symm)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,same⟩

#print axioms vp_canonical_cut_exists
#print axioms vp_canonical_cut_unique
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

