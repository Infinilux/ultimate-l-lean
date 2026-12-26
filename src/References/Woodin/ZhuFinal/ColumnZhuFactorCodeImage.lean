import ColumnZhuCodeImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

theorem zhu_factor_code_image (e : FullMap M E)
    {w R S D b C μ P L V F X γ Y o I δ k U f : M.Domain} {H Q h B Qr s : E.Domain}
    (real : Baire_d J w R) (data:ZhuDegreeData Z R D b C)
    (ul:Maximal_d (ℳ:=M) D μ) (cone:ZhuConeMeasure (M:=M) D C μ)
    (body:ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ ZhuPositive (M:=M) b D C p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X) (space : M.IsFunctionSpace J Y R γ)
    (oγ : M.IsOrdinal γ) (og : M.mem o γ) (YX : M.MemberSubset Y X) (sg : M.MemberSubset S γ)
    (read : FactorCollapseRead e X H Q h B)
    (sf : FactorValue e Q h f s) (sc : FactorConst (M:=M) R S f)
    (ordδ : E.IsOrdinal (e.map δ))
    (rf : E.IsSetFunctionFromTo JE Qr (e.map Y) (e.map δ))
    (rs : E.IsSetSurjectiveOnto JE Qr (e.map Y) (e.map δ))
    (rr : ∀ f g a b,Rd_entry_d (e.map f) a Qr → Rd_entry_d (e.map g) b Qr →
        (a=b ↔ ∃ p,E.mem (e.map p) H ∧ GroundEqOn f g p) ∧
        (E.mem a b ↔ ∃ p,E.mem (e.map p) H ∧ GroundMemOn f g p))
    (inv : ∀ f,M.mem f I ↔ M.mem f Y ∧ ZhuInvariant (M:=M) b f)
    (konto : M.IsSetSurjectiveOnto J k I δ)
    (rk : ∀ f a,Rd_entry_d f a k → Rd_entry_d (e.map f) (e.map a) Qr)
    (uc : ZhuCodeImage (M:=M) b D C S I δ k U) :
    s=e.map U := by
  have sub p (pg : E.mem (e.map p) H) := ((pc p).mp (gen.proper p pg).1).1
  have align := zhu_factor_ordinal_image Z ZE e real body gen secs space oγ og YX read ordδ rf rs rr
  have rep f a (fi : M.mem f I) (fa : Rd_entry_d f a k) :
      FactorValue e Q h f (e.map a) := by
    have fy := ((inv f).mp fi).1
    obtain ⟨b,bB,fb⟩ := read.total f (YX f fy)
    exact (align f (e.map a) b fy (rk f a fa) fb).symm ▸ fb
  apply ZE.1.eq_of_same_members s (e.map U)
  intro a
  constructor
  · intro as
    obtain ⟨g,gX,ga⟩ := read.onto a (read.trans s (read.bounds f s sf).2 a as)
    obtain ⟨p,pg,hit⟩ := (factor_member_const Z e read ga sf sc sub).mp as
    obtain ⟨u,uy,eq⟩ := factor_truncate_section Z og secs space gX (sub p pg) (fun x xp=>by
      obtain ⟨y,xy,ys⟩ := hit x xp
      exact ⟨y,sg y ys,xy⟩)
    obtain ⟨b,bB,ub⟩ := read.total u (YX u uy)
    have ab := (read.eq_read g u a b ga ub).mpr ⟨p,pg,eq⟩
    subst b
    obtain ⟨d,dδ,ud⟩ := rf.2.2 _ (e.mem.mpr uy)
    have da := align u d a uy ud ub
    subst d
    obtain ⟨a₀,aδ,rfl⟩ := (e.full δ a).mp dδ
    obtain ⟨v,vi,va⟩ := konto a₀ aδ
    have vp := rep v a₀ vi va
    have on := (zhu_on_cone_generic Z data ul cone pc order gen ((space v).mp ((inv v).mp vi).1) ((inv v).mp vi).2).mpr
      ((factor_member_const Z e read vp sf sc sub).mp as)
    exact e.mem.mpr ((uc a₀).mpr ⟨aδ,v,vi,va,on⟩)
  · intro au
    obtain ⟨a₀,aU,rfl⟩ := (e.full U a).mp au
    obtain ⟨aδ,v,vi,va,on⟩ := (uc a₀).mp aU
    have vp := rep v a₀ vi va
    exact (factor_member_const Z e read vp sf sc sub).mpr
      ((zhu_on_cone_generic Z data ul cone pc order gen ((space v).mp ((inv v).mp vi).1) ((inv v).mp vi).2).mp on)

#print axioms zhu_factor_code_image
end UltimateL.RouteCol
