import ColumnFactorConstOrdinalImage
import ColumnZhuFactorOrdinalImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

theorem zhu_factor_const_ordinal_image (e : FullMap M E)
    {w R P L V F X γ Y o δ f : M.Domain} {H Q h B Qr d : E.Domain}
    (real : Baire_d J w R)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X) (space : M.IsFunctionSpace J Y R γ)
    (oγ : M.IsOrdinal γ) (og : M.mem o γ) (YX : M.MemberSubset Y X)
    (read : FactorCollapseRead e X H Q h B)
    (df : FactorValue e Q h f d) (cc : FactorConst (M:=M) R γ f)
    (ordδ : E.IsOrdinal (e.map δ))
    (rf : E.IsSetFunctionFromTo JE Qr (e.map Y) (e.map δ))
    (rs : E.IsSetSurjectiveOnto JE Qr (e.map Y) (e.map δ))
    (rr : ∀ f g a b,Rd_entry_d (e.map f) a Qr → Rd_entry_d (e.map g) b Qr →
        (a=b ↔ ∃ p,E.mem (e.map p) H ∧ GroundEqOn f g p) ∧
        (E.mem a b ↔ ∃ p,E.mem (e.map p) H ∧ GroundMemOn f g p)) :
    d=e.map δ := by
  have sub p (pg : E.mem (e.map p) H) := (pc.sub p (gen.proper p pg).1)
  have align := zhu_factor_ordinal_image Z ZE e real pc gen secs space oγ og YX read ordδ rf rs rr
  apply ZE.1.eq_of_same_members d (e.map δ)
  intro a
  constructor
  · intro ad
    obtain ⟨g,gX,ga⟩ := read.onto a (read.trans d (read.bounds f d df).2 a ad)
    obtain ⟨p,pg,hit⟩ := (factor_member_const Z e read ga df cc sub).mp ad
    obtain ⟨u,uy,eq⟩ := factor_truncate_section Z og secs space gX (sub p pg) (fun x xp=>by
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
    obtain ⟨p,pg⟩ := gen.inhabited
    exact (factor_member_const Z e read vb df cc sub).mpr ⟨p,pg,fun x xp=>by
      obtain ⟨y,yg,xy⟩ := ((space v).mp vy).2.2 x (sub p pg x xp)
      exact ⟨y,xy,yg⟩⟩

#print axioms zhu_factor_const_ordinal_image
end UltimateL.RouteCol
