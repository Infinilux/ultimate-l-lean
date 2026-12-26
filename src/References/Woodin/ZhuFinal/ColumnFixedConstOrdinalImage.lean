import ColumnFixedLevelSections
import UBMaximalCodeStable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP Z
local_alias "JE" => kp_pair_l KE

theorem fixed_const_ordinal_image
    {R V X γ Y o δ f H Q h B Qr d : M.Domain}
    (ultra : Maximal_d (ℳ:=M) R H)
    (secs : M.IsFunctionSpace J X R V) (space : M.IsFunctionSpace J Y R γ)
    (oγ : M.IsOrdinal γ) (og : M.mem o γ) (YX : M.MemberSubset Y X)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (df : FactorValue (factorId M) Q h f d) (cc : FactorConst (M:=M) R γ f)
    (ordδ : M.IsOrdinal δ)
    (rf : M.IsSetFunctionFromTo JE Qr Y δ)
    (rs : M.IsSetSurjectiveOnto JE Qr Y δ)
    (rr : ∀ f g a b,Rd_entry_d f a Qr → Rd_entry_d g b Qr →
        (a=b ↔ ∃ p,M.mem p H ∧ GroundEqOn f g p) ∧
        (M.mem a b ↔ ∃ p,M.mem p H ∧ GroundMemOn f g p)) :
    d=δ := by
  let e := factorId M
  have sub p (pg : M.mem p H) := ultra.1.1 p pg
  have align := fixed_ordinal_image Z ultra secs space oγ og YX read ordδ rf rs rr
  apply Z.1.eq_of_same_members d (e.map δ)
  intro a
  constructor
  · intro ad
    obtain ⟨g,gX,ga⟩ := read.onto a (read.trans d (read.bounds f d df).2 a ad)
    obtain ⟨p,pg,hit⟩ := (factor_member_const Z e read ga df cc sub).mp ad
    obtain ⟨u,uy,eq⟩ := fixed_truncate_section Z og secs space gX (sub p pg) (fun x xp=>by
      obtain ⟨y,xy,yg⟩ := hit x xp
      exact ⟨y,yg,xy⟩)
    obtain ⟨b,bB,ub⟩ := read.total u (YX u uy)
    have ab := (read.eq_read g u a b ga ub).mpr ⟨p,pg,eq⟩
    subst b
    obtain ⟨v,vd,uv⟩ := rf.2.2 _ (e.mem.mpr uy)
    exact (align u v a uy uv ub) ▸ vd
  · intro aδ
    obtain ⟨u,uy,ua⟩ := rs a aδ
    obtain ⟨v,vy,rfl⟩ := (e.full Y u).mp uy
    obtain ⟨b,bB,vb⟩ := read.total v (YX v vy)
    have ab := align v a b vy ua vb
    subst b
    let p := R
    have pg := ultra.1.2.1
    exact (factor_member_const Z e read vb df cc sub).mpr ⟨p,pg,fun x xp=>by
      obtain ⟨y,yg,xy⟩ := ((space v).mp vy).2.2 x (sub p pg x xp)
      exact ⟨y,xy,yg⟩⟩

#print axioms fixed_const_ordinal_image
end UltimateL.RouteCol
