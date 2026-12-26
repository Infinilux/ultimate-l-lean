import ColumnFixedDegreeAlign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_level_transfer {D V X H Q h B o p R S t tStar γ Y I δ k ξ : M.Domain}
    (deg : RelDegreeSpace R S D) (martin : RelMartin R S D H)
    (ultra : Maximal_d (ℳ:=M) D H)
    (space : M.IsFunctionSpace J X D V) (tr : M.TransitiveSet V) (ov : M.mem o V)
    (od : ∀a,M.mem a V→Ob_d p a)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (align : FixedDegreeAligned (M:=M) D R V X H Q h B t tStar)
    (og : M.IsOrdinal γ) (oγ : M.mem o γ) (γV : M.MemberSubset γ V)
    (tab : VpRankTable Z R S γ Y I δ k)
    (data : ∀α,M.mem α γ→∃y b,M.mem y V∧M.mem b V∧FixedJaCert (M:=M) t α y b)
    (ξδ : M.mem ξ δ) :
    ∃ y,M.mem y B ∧ Ja_d tStar ξ y := by
  obtain ⟨F,Qr,fspace,rf,rs,rk,rr⟩ := fixed_degree_rank_map Z deg martin ultra tab
  have YX := fixed_ordinal_sections Z γV space fspace
  obtain ⟨f,fF,fξ⟩ := rs ξ ξδ
  obtain ⟨a,aB,fa⟩ := read.total f (YX f fF)
  have same := fixed_ordinal_image Z ultra space fspace og oγ YX read tab.ordinal rf rs rr f ξ a fF fξ fa
  subst a
  obtain ⟨g,c,gX,cX,cd⟩ := fixed_level_sections Z space ((fspace f).mp fF) od data
  obtain ⟨y,yB,gy⟩ := read.total g gX
  obtain ⟨b,bB,cb⟩ := read.total c cX
  obtain ⟨ft,tx,tconst,tv⟩ := align.seed_value
  let φ : Formula 1 4 := fixedJaCert_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cl : φ.FreeClosed := fixedJaCert_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have result := (fixed_los_native4 Z ultra space tr ov od read tv fa gy cb (φ:=φ) (fixedJaCert_delta ..) cl
    (A:=fun t α y b=>FixedJaCert (M:=M) t α y b) (C:=fun t α y b=>FixedJaCert (M:=M) t α y b)
    (fun ρ=>fixedJaCert_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (fun ρ=>fixedJaCert_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))).mp (by
      refine ⟨D,ultra.1.2.1,fun d dd=>?_⟩
      obtain ⟨α,_,da⟩ := ((fspace f).mp fF).2.2 d dd
      obtain ⟨y,_,dy⟩ := ((space g).mp gX).2.2 d dd
      obtain ⟨b,_,db⟩ := ((space c).mp cX).2.2 d dd
      exact ⟨t,α,y,b,(factor_const_read Z tconst d t).mpr ⟨dd,rfl⟩,da,dy,db,cd d α y b da dy db⟩)
  exact ⟨y,yB,fixedJaCert_value Z result⟩

theorem fixed_forward_membership {D V X H Q h B o p R t tStar y b : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D H)
    (space : M.IsFunctionSpace J X D V) (tr : M.TransitiveSet V) (ov : M.mem o V)
    (od : ∀a,M.mem a V→Ob_d p a)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (align : FixedDegreeAligned (M:=M) D R V X H Q h B t tStar)
    (yv : M.mem y V) (yr : M.mem y R) (bv : M.mem b V) (cert : La0_d t b y) :
    La_d tStar y := by
  obtain ⟨ft,tx,tconst,tv⟩ := align.seed_value
  obtain ⟨fy,yx,yconst,yv'⟩ := align.const_real y yv yr
  obtain ⟨fb,bx,bconst⟩ := fixed_const_section Z bv space
  obtain ⟨b',bB,bb⟩ := read.total fb bx
  let φ : Formula 1 3 := la0_m (.bound 0) (.bound 1) (.bound 2)
  have cl : φ.FreeClosed := la0_m_freeClosed _ _ _ rfl rfl rfl
  have cert' := (fixed_los_native3 Z ultra space tr ov od read tv bb yv' (φ:=φ) (la0_delta_l ..) cl
    (A:=fun t b y=>La0_d t b y) (C:=fun t b y=>La0_d t b y)
    (fun ρ=>la0_sat_l K ρ (.bound 0) (.bound 1) (.bound 2))
    (fun ρ=>la0_sat_l K ρ (.bound 0) (.bound 1) (.bound 2))).mp ⟨D,ultra.1.2.1,fun d dd=>⟨t,b,y,
      (factor_const_read Z tconst d t).mpr ⟨dd,rfl⟩,(factor_const_read Z bconst d b).mpr ⟨dd,rfl⟩,
      (factor_const_read Z yconst d y).mpr ⟨dd,rfl⟩,cert⟩⟩
  exact (la_witness_l tStar Z.1 y).mpr ⟨b',cert'⟩

#print axioms fixed_level_transfer
#print axioms fixed_forward_membership
end UltimateL.RouteCol
