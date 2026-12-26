import UBDerivedStemBound
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2000000

include Z ZE in
/-- Literal finite-stem endpoint for the inverse derived model:
each real in an accepted stem lies in a small actual forcing
extension over one common final HOD. The relevant local bound is
canonical and its required preservation is precisely the output
of the Prikry master lemma. -/
theorem vp_preserved_stem_real (e : FullMap M E) {w R S D F s n a x H₀ U : M.Domain}
    {g T q : E.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀ i,M.mem i S→M.IsOrdinal i)
    (space : Fseq_space_d J w D F) (degrees : RelDegreeSpace R S D)
    (sf : M.mem s F) (sn : M.IsSetFunctionFromTo J s n D) (no : M.IsOrdinal n)
    (bound : VpStemBound Z S w s a)
    (inside : ∃ i d,Rd_entry_d i d s∧M.mem x d)
    (seed : Seed (M:=M) S R U) (all : ∀ b,La_d U b)
    (ords : ∀ i,E.IsOrdinal i→∃ j,e.map j=i)
    (real' : Baire_d I (e.map w) (e.map R))
    (gf : E.IsSetFunctionFromTo I g (e.map w) (e.map D))
    (ss : E.MemberSubset (e.map s) g)
    (base : KPair_d E T (e.map S) g)
    (p0 : KPair_d M H₀ S s)
    (pair : KPair_d E q (e.map H₀) g)
    (preserve : ∀ B,E.MemberSubset B (e.map a)→Ob_d q B→
      ∃ A,M.MemberSubset A a∧Hb_d H₀ A∧e.map A=B) :
    ∃ l z H,∃(ha : Hb_d T (e.map a)) (hl : Hb_d T (e.map l)) (hz : Hb_d T (e.map z)),
      M.MemberSubset H a ∧
      let N := hb_model_l ZE T
      let W := hb_model_zf_l ZE T
      let a' : N.Domain := ⟨e.map a,ha⟩
      let l' : N.Domain := ⟨e.map l,hl⟩
      let z' : N.Domain := ⟨e.map z,hz⟩
      let G := fun p : N.Domain=>E.mem p.val (e.map H)
      let Q := extension_l N W a' l' z' G
      Cond_order_d N a' l' z' ∧ Generic_d N a' l' z' G ∧
        ∃ j : FullMap Q E,(∃ y,j.map y=e.map x) ∧
          ∀ b y,Gval_d N a' l' z' G b y→j.map y=b.val := by
  obtain ⟨i,d,id,xd⟩ := inside
  obtain ⟨k,kpair,ks⟩ := id
  have non : ∃ b,M.mem b s := ⟨k,ks⟩
  obtain ⟨A,E₀,sub,basis,ef,eo⟩ := vp_stem_basis_counted Z S real ad dc ord space degrees sf non
  have xa := (basis x).mpr ⟨i,d,⟨k,kpair,ks⟩,xd⟩
  have od := vp_stem_basis_ob Z S p0 basis
  obtain ⟨a₀,l,z,Udig,h,oa,lh,zh,uh,index,_,_,typed,order,point⟩ :=
    vp_small_ordinal_forcing Z H₀ real ad dc sub od ⟨E₀,ef,eo⟩
  have eq := vp_stem_bound_unique Z S bound (.inr ⟨non,A,H₀,basis,p0,index⟩)
  subst a₀
  obtain ⟨H,Hsub,gen,read⟩ := point x xa
  have sn' := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full sn
  have no' := (KP.kp_ord_image_l K KE e.map e.inj e.full).mp no
  have p0' : KPair_d E (e.map H₀) (e.map S) (e.map s) :=
    (image_kpair_iff_l K ZE.1 e.map e.inj e.full).mp p0
  obtain ⟨po,qo,tq⟩ := vp_stem_parameters ZE base p0' pair no' sn' gf ss
  have so := (ordered_pair_ob ZE base).1
  have ro := baire_is_ob ZE (p:=T) real'
  obtain ⟨v,vpair⟩ := I.total (e.map S) (e.map R)
  have vo := ob_pair_l ZE T so ro vpair
  have uo := ob_trans_l ZE vo (seed_ob ZE vpair (vp_seed_image ZE Z e seed))
  have up y (yh : Hb_d H₀ y) : Hb_d T (e.map y) :=
    vp_ground_hod_up Z ZE e ords seed.transitive all uo po yh
  have ha := up a (ha_ordinal_l Z false H₀ oa)
  have hl := up l lh
  have hz := up z zh
  have hu := up Udig uh
  refine ⟨l,z,H,ha,hl,hz,Hsub,?_⟩
  exact vp_preserved_real_extension Z ZE e (U:=⟨Udig,uh⟩) order gen Hsub typed read ha hl hz hu
    (fun B Bs Bh=>by
      obtain ⟨A,_,ah,eq⟩ := preserve B Bs (ob_trans_l ZE tq (oa_bracket_l.mp (ha_oa_l Bh)))
      exact ⟨A,ah,eq⟩)

#print axioms vp_preserved_stem_real
end UltimateL.HODSeat.RelativeDegree.Vopenka
