import ColumnFactorOrdinalImage
import ColumnZhuFactorConstCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

theorem zhu_factor_ordinal_image (e : FullMap M E)
    {w R P L V F X γ Y o δ : M.Domain} {H Q h B Qr : E.Domain}
    (_real : Baire_d J w R)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X) (space : M.IsFunctionSpace J Y R γ)
    (oγ : M.IsOrdinal γ) (og : M.mem o γ) (YX : M.MemberSubset Y X)
    (read : FactorCollapseRead e X H Q h B)
    (ordδ : E.IsOrdinal (e.map δ))
    (rf : E.IsSetFunctionFromTo JE Qr (e.map Y) (e.map δ))
    (rs : E.IsSetSurjectiveOnto JE Qr (e.map Y) (e.map δ))
    (rr : ∀ f g a b,Rd_entry_d (e.map f) a Qr → Rd_entry_d (e.map g) b Qr →
        (a=b ↔ ∃ p,E.mem (e.map p) H ∧ GroundEqOn f g p) ∧
        (E.mem a b ↔ ∃ p,E.mem (e.map p) H ∧ GroundMemOn f g p)) :
    ∀ f a b,M.mem f Y → Rd_entry_d (e.map f) a Qr → FactorValue e Q h f b → a=b := by
  let eY := e.map Y
  let eδ := e.map δ
  obtainₛ T,tr := ⟪b ∈ B | ∃f∈eY,∃t,rd_entry0_sat_l(f,t,Q) ∧ rd_entry0_sat_l(t,b,h)⟫
  have tin f b (fy : M.mem f Y) (fb : FactorValue e Q h f b) : E.mem b T := by
    obtain ⟨q,fq,qb⟩ := fb
    exact (tr b).mpr ⟨(read.bounds f b ⟨q,fq,qb⟩).2,e.map f,e.mem.mpr fy,q,fq,qb⟩
  have tonto b (bT : E.mem b T) : ∃ f,M.mem f Y ∧ FactorValue e Q h f b := by
    obtain ⟨_,f,fy,q,fq,qb⟩ := (tr b).mp bT
    obtain ⟨f₀,fy₀,rfl⟩ := (e.full Y f).mp fy
    exact ⟨f₀,fy₀,q,fq,qb⟩
  have trans : E.TransitiveSet T := by
    intro b bT a ab
    obtain ⟨g,gy,gb⟩ := tonto b bT
    obtain ⟨f,fx,fa⟩ := read.onto a (read.trans b ((tr b).mp bT).1 a ab)
    obtain ⟨p,pg,hit⟩ := (read.mem_read f g a b fa gb).mp ab
    obtain ⟨f',fy,eq⟩ := factor_truncate_section Z og secs space fx
      (pc.sub p (gen.proper p pg).1) (fun x xp=>by
        obtain ⟨y,z,xy,xz,yz⟩ := hit x xp
        exact ⟨y,oγ.transitive z (((space g).mp gy).output_mem_of_pairMember xz) y yz,xy⟩)
    obtain ⟨a',aB,gfa⟩ := read.total f' (YX f' fy)
    have aa := (read.eq_read f f' a a' fa gfa).mpr ⟨p,pg,eq⟩
    exact aa.symm ▸ tin f' a' fy gfa
  have valunique {g a b} (gy : M.mem g Y) (ga : FactorValue e Q h g a) (gb : FactorValue e Q h g b) : a=b := by
    obtain ⟨p,pg⟩ := gen.inhabited
    exact (read.eq_read g g a b ga gb).mpr ⟨p,pg,fun x xp=>by
      obtain ⟨y,_,xy⟩ := ((space g).mp gy).2.2 x ((pc.sub p (gen.proper p pg).1) x xp)
      exact ⟨y,xy,xy⟩⟩
  obtainₛ (point) C,cf,cr := ⟪f ∈ eY ↦ b ∈ T | ∃ q,rd_entry0_sat_l(f,q,Q) ∧ rd_entry0_sat_l(q,b,h)⟫ using JE
  case value =>
    intro f fy
    obtain ⟨g,gy,rfl⟩ := (e.full Y f).mp fy
    obtain ⟨b,bB,gb⟩ := read.total g (YX g gy)
    exact ⟨b,tin g b gy gb,gb,fun a ga=>valunique gy gb ga⟩
  have cb f b (fy : M.mem f Y) (fb : FactorValue e Q h f b) : Rd_entry_d (e.map f) b C := (cr _ _).mpr ⟨e.mem.mpr fy,fb⟩
  have cr' f b (fb : Rd_entry_d (e.map f) b C) : FactorValue e Q h f b := ((cr _ _).mp fb).2
  have onto b (bT : E.mem b T) : ∃ f,E.mem f eY ∧ Rd_entry_d f b C := by
    obtain ⟨g,gy,gb⟩ := tonto b bT
    exact ⟨e.map g,e.mem.mpr gy,cb g b gy gb⟩
  obtainₛ Reln,_rel,rel := ⟪f,g ∈ eY | ∃a b,rd_entry0_sat_l(f,a,Qr) ∧ rd_entry0_sat_l(g,b,Qr) ∧ a∈b⟫ using JE
  have relread f g a b (fa : Rd_entry_d f a Qr) (gb : Rd_entry_d g b Qr) :
      Rd_entry_d f g Reln ↔ E.mem a b := by
    constructor
    · intro fg
      obtain ⟨_,_,a',b',fa',gb',ab⟩ := (rel f g).mp fg
      rwa [rf.1.2 f a' a fa' fa,rf.1.2 g b' b gb' gb] at ab
    · intro ab
      exact (rel f g).mpr ⟨rf.input_mem_of_pairMember fa,rf.input_mem_of_pairMember gb,a,b,fa,gb,ab⟩
  have cmp f g a b (fa : Rd_entry_d f a C) (gb : Rd_entry_d g b C) :
      Rd_entry_d f g Reln ↔ E.mem a b := by
    obtain ⟨f₀,fy,rfl⟩ := (e.full Y f).mp (cf.input_mem_of_pairMember fa)
    obtain ⟨g₀,gy,rfl⟩ := (e.full Y g).mp (cf.input_mem_of_pairMember gb)
    obtain ⟨a',_,fa'⟩ := rf.2.2 _ (e.mem.mpr fy)
    obtain ⟨b',_,gb'⟩ := rf.2.2 _ (e.mem.mpr gy)
    exact (relread _ _ _ _ fa' gb').trans ((rr f₀ g₀ a' b' fa' gb').2.trans
      (read.mem_read f₀ g₀ a b (cr' f₀ a fa) (cr' g₀ b gb)).symm)
  have make {D A : E.Domain} (tr : E.TransitiveSet A) (df : E.IsSetFunctionFromTo JE D eY A)
      (sur : ∀a,E.mem a A→∃f,E.mem f eY ∧ Rd_entry_d f a D)
      (cmp : ∀ f g a b,Rd_entry_d f a D→Rd_entry_d g b D→(Rd_entry_d f g Reln ↔ E.mem a b)) :
      Wc_map_d eY Reln A D := ⟨tr,fn0_of_function_l KE df,sur,fun f fy a aa fa b bb=>by
        constructor
        · intro ba
          obtain ⟨g,gy,gb⟩ := sur b bb
          exact ⟨g,gy,(cmp g f b a gb fa).mpr ba,gb⟩
        · rintro ⟨g,gy,gf,gb⟩
          exact (cmp g f b a gb fa).mp gf⟩
  have one := make trans cf onto cmp
  have two := make ordδ.transitive rf (fun a aa=>rs a aa) relread
  have eq := one.graph_unique_l ZE two
  intro f a b fy fa fb
  exact rf.1.2 _ _ _ fa (eq ▸ cb f b fy fb)

#print axioms zhu_factor_ordinal_image
end UltimateL.RouteCol
