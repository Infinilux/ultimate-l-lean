import ColumnFixedMarkerHC
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- One rooted real HC code makes the actual old marker family
hereditarily countable in every factor on its relative cone. The
whole local real space is not claimed to be HC. -/
theorem fixed_hc_object_on_cone {w R S H : M.Domain}
    (real : Baire_d J w R) (hc : HCActual (M:=M) w H) :
    ∃c,M.mem c R∧∀y,M.mem y R→RelLe S c y→∀T (_seed : Seed (M:=M) S y T),
      ∃v C : (relativeModel Z T).Domain,v.val=w∧C.val=H∧
      HCActual (M:=relativeModel Z T) v C := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨U,h,cover⟩ := hc
  obtain ⟨c,D,F,cf,code⟩ := kc_object_encode_l Z real.1 ow idx cover
  have cR := (real.2 c).mpr (fn0_function_l K cf.1)
  refine ⟨c,cR,?_⟩
  intro y yr cy T seed
  let N := relativeModel Z T
  let W := la_model_zf_l T Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨p,U',pp,tc,cl⟩ := cy
  have eq : U'=T := (show Seed (M:=M) S y U' from ⟨p,pp,tc⟩).unique Z seed
  let b : N.Domain := ⟨c,eq ▸ cl⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have ew : e.map v=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K vw)).symm
  obtain ⟨z,ze,zv⟩ := vw.1.1
  have eo : e.map z=o := Z.1.eq_of_same_members _ _ fun a=>⟨fun h=>by
    obtain ⟨u,uz,_⟩ := (e.full z a).mp h
    exact (ze u uz).elim,fun h=>(oe a h).elim⟩
  obtain ⟨f',g',idx'⟩ := kc_index_exists_l W vw
  obtain ⟨ef,eg⟩ := kc_index_unique Z (ew ▸ idx'.image_l W Z e.map e.inj e.full vw) idx
  have bf : Fn0_d v v b := (rq_fn_image_l W Z e.map e.inj e.full v v b).mpr (ew.symm ▸ cf.1)
  have cp : Kc_iso_d (e.map v) (e.map z) (e.map f') (e.map g') (e.map b) D U F H := by
    rw [ew,eo,ef,eg]
    exact code
  obtain ⟨C,S₁,Y,G,cert,eqC⟩ := hc_pull_code_cert W Z e vw idx' bf cp
  have gf := fn0_function_l (ZF.modelsKP W) cert.fn_l
  have bij : N.IsSetBijectionFromTo I G S₁ Y := ⟨⟨gf,fun a b c ac bc=>cert.2.2.2.2.2.2.1 a (gf.input_mem_of_pairMember ac) b (gf.input_mem_of_pairMember bc) c (gf.output_mem_of_pairMember ac) ac bc⟩,cert.2.2.2.2.2.1⟩
  obtain ⟨L,inv⟩ := ZF.exists_inverseBijection W I bij
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection W I cert.1
  obtain ⟨N₀,ni⟩ := ZF.exists_compositionInjection W I inv.1 ii
  refine ⟨v,C,ew,eqC,Y,N₀,cert.2.2.2.1,(fn0_function_l (ZF.modelsKP W) cert.fn_l).output_mem_of_pairMember cert.root_l,fn0_of_function_l (ZF.modelsKP W) ni.1,?_⟩
  exact fun a _ b' _ n _ an bn=>ni.2 a b' n an bn

#print axioms fixed_hc_object_on_cone
end UltimateL.RouteCol
