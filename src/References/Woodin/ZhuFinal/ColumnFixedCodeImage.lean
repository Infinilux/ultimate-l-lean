import ColumnFixedOnCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP Z
local_alias "JE" => kp_pair_l KE

theorem fixed_code_image
    {R S D U V X γ Y F o I δ k A f Q h B Qr s : M.Domain}
    (deg : RelDegreeSpace R S D) (martin : RelMartin R S D U)
    (ultra : Maximal_d (ℳ:=M) D U)
    (secs : M.IsFunctionSpace J X D V) (space : M.IsFunctionSpace J F D γ)
    (oγ : M.IsOrdinal γ) (og : M.mem o γ) (YX : M.MemberSubset F X) (sg : M.MemberSubset S γ)
    (read : FactorCollapseRead (factorId M) X U Q h B)
    (sf : FactorValue (factorId M) Q h f s) (sc : FactorConst (M:=M) D S f)
    (ordδ : M.IsOrdinal δ)
    (rf : M.IsSetFunctionFromTo JE Qr F δ)
    (rs : M.IsSetSurjectiveOnto JE Qr F δ)
    (rr : ∀ f g a b,Rd_entry_d f a Qr → Rd_entry_d g b Qr →
        (a=b ↔ ∃ p,M.mem p U ∧ GroundEqOn f g p) ∧
        (M.mem a b ↔ ∃ p,M.mem p U ∧ GroundMemOn f g p))
    (tab : VpRankTable Z R S γ Y I δ k)
    (rk : ∀ f g a,M.mem f I → M.mem g F → VpDegreeFactor (M:=M) R S D f g → Rd_entry_d f a k → Rd_entry_d g a Qr)
    (uc : VpCodeImage (M:=M) R S I δ k A) :
    s=A := by
  let e := factorId M
  have sub p (pg : M.mem p U) := ultra.1.1 p pg
  have align := fixed_ordinal_image Z ultra secs space oγ og YX read ordδ rf rs rr
  have rep f a (fi : M.mem f I) (fa : Rd_entry_d f a k) :
      ∃g,M.mem g F ∧ VpDegreeFactor (M:=M) R S D f g ∧ FactorValue (factorId M) Q h g a := by
    obtain ⟨g,gf,fac⟩ := vp_invariant_factor Z deg ((tab.space f).mp ((tab.inv f).mp fi).1) ((tab.inv f).mp fi).2
    have gy := (space g).mpr gf
    obtain ⟨b,bB,gb⟩ := read.total g (YX g gy)
    exact ⟨g,gy,fac,(align g a b gy (rk f g a fi gy fac fa) gb).symm ▸ gb⟩
  apply Z.1.eq_of_same_members s A
  intro a
  constructor
  · intro as
    obtain ⟨g,gX,ga⟩ := read.onto a (read.trans s (read.bounds f s sf).2 a as)
    obtain ⟨p,pg,hit⟩ := (factor_member_const Z e read ga sf sc sub).mp as
    obtain ⟨u,uy,eq⟩ := fixed_truncate_section Z og secs space gX (sub p pg) (fun x xp=>by
      obtain ⟨y,xy,ys⟩ := hit x xp
      exact ⟨y,sg y ys,xy⟩)
    obtain ⟨b,bB,ub⟩ := read.total u (YX u uy)
    have ab := (read.eq_read g u a b ga ub).mpr ⟨p,pg,eq⟩
    subst b
    obtain ⟨d,dδ,ud⟩ := rf.2.2 _ (e.mem.mpr uy)
    have da := align u d a uy ud ub
    subst d
    obtain ⟨v,vi,va⟩ := tab.onto a dδ
    obtain ⟨u,uy,fac,up⟩ := rep v a vi va
    have on := (fixed_on_cone_filter Z deg martin fac ((space u).mp uy)).mpr
      ((factor_member_const Z e read up sf sc sub).mp as)
    exact (uc a).mpr ⟨dδ,v,vi,va,on⟩
  · intro au
    obtain ⟨aδ,v,vi,va,on⟩ := (uc a).mp au
    obtain ⟨u,uy,fac,up⟩ := rep v a vi va
    exact (factor_member_const Z e read up sf sc sub).mpr
      ((fixed_on_cone_filter Z deg martin fac ((space u).mp uy)).mp on)

#print axioms fixed_code_image
end UltimateL.RouteCol
