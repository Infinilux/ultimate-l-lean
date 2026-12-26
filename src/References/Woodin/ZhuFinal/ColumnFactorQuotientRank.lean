import ColumnPositiveFactorExtensional
import YesMetaZFC.SetTheory.Collapse.RelationMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

structure PositiveOrdinalRank (e : FullMap M E) (P H Q Γ : E.Domain) : Prop where
  ordinal : E.IsOrdinal Γ
  fn : E.IsSetFunctionFromTo JE Q P Γ
  eq_read : ∀ f g a b,Rd_entry_d (e.map f) a Q → Rd_entry_d (e.map g) b Q →
    (a=b ↔ ∃ p,E.mem (e.map p) H ∧ GroundEqOn f g p)
  lt_read : ∀ f g a b,Rd_entry_d (e.map f) a Q → Rd_entry_d (e.map g) b Q →
    (E.mem a b ↔ ∃ p,E.mem (e.map p) H ∧ GroundMemOn f g p)

theorem factor_quotient_rank (e : FullMap M E) {R V η X P K' : M.Domain}
    {H Q C T L Γ : E.Domain}
    (quo : PositiveFactorQuotient ZE e (e.map X) H Q C T)
    (ord : PositiveOrdinalRank ZE e (e.map P) H L Γ)
    (kf : M.IsSetFunctionFromTo J K' X P)
    (kr : ∀ f g,Rd_entry_d f g K' → FactorRankSection Z R V η f g)
    (all : ∀ f,M.mem f X → Fn0_d R V f)
    (sub : ∀ p,E.mem (e.map p) H → M.MemberSubset p R) :
    ∃ F,E.IsSetFunctionFromTo JE F C Γ ∧
      ∀ a b u v,Rd_entry_d a b T → Rd_entry_d a u F → Rd_entry_d b v F → E.mem u v := by
  have kE := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full kf
  let K₀ := e.map K'
  have ent (f g : M.Domain) : Rd_entry_d f g K' ↔ Rd_entry_d (e.map f) (e.map g) K₀ :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 f g K'
  have choose a (ac : E.mem a C) : ∃ f g u,M.mem f X ∧ Rd_entry_d (e.map f) a Q ∧
      Rd_entry_d f g K' ∧ Rd_entry_d (e.map g) u L ∧ E.mem u Γ := by
    obtain ⟨x,xX,xa⟩ := quo.onto a ac
    obtain ⟨f,fx,rfl⟩ := (e.full X x).mp xX
    obtain ⟨g,gp,fg⟩ := kf.2.2 f fx
    obtain ⟨u,uΓ,gu⟩ := ord.fn.2.2 (e.map g) (e.mem.mpr gp)
    exact ⟨f,g,u,fx,xa,fg,gu,uΓ⟩
  have eq_on {f f' g g' p : M.Domain} (fg : Rd_entry_d f g K') (f'g' : Rd_entry_d f' g' K')
      (ph : E.mem (e.map p) H) (read : GroundEqOn f f' p) : GroundEqOn g g' p := by
    intro x xp
    obtain ⟨a,xa,xa'⟩ := read x xp
    have xx := sub p ph x xp
    have af := fn0_function_l K (all f (kf.input_mem_of_pairMember fg))
    have af' := fn0_function_l K (all f' (kf.input_mem_of_pairMember f'g'))
    have r := kr f g fg
    have r' := kr f' g' f'g'
    obtain ⟨u,uη,xu⟩ := (fn0_function_l K r.1).2.2 x xx
    obtain ⟨v,vη,xv⟩ := (fn0_function_l K r'.1).2.2 x xx
    have ra := r.2 x xx a (af.output_mem_of_pairMember xa) u uη xa xu
    have rb := r'.2 x xx a (af'.output_mem_of_pairMember xa') v vη xa' xv
    exact ⟨u,xu,(rk_unique_l J Z.1 ra rb).symm ▸ xv⟩
  have lt_on {f f' g g' p : M.Domain} (fg : Rd_entry_d f g K') (f'g' : Rd_entry_d f' g' K')
      (ph : E.mem (e.map p) H) (read : GroundMemOn f f' p) : GroundMemOn g g' p := by
    intro x xp
    obtain ⟨a,b,xa,xb,ab⟩ := read x xp
    have xx := sub p ph x xp
    have af := fn0_function_l K (all f (kf.input_mem_of_pairMember fg))
    have af' := fn0_function_l K (all f' (kf.input_mem_of_pairMember f'g'))
    have r := kr f g fg
    have r' := kr f' g' f'g'
    obtain ⟨u,uη,xu⟩ := (fn0_function_l K r.1).2.2 x xx
    obtain ⟨v,vη,xv⟩ := (fn0_function_l K r'.1).2.2 x xx
    have ra := r.2 x xx a (af.output_mem_of_pairMember xa) u uη xa xu
    have rb := r'.2 x xx b (af'.output_mem_of_pairMember xb) v vη xb xv
    exact ⟨u,v,xu,xv,ZF.rk_member_l J Z ra rb ab⟩
  have pull {f g : E.Domain} (fg : Rd_entry_d f g K₀) :
      ∃ f0 g0,Rd_entry_d f0 g0 K' ∧ e.map f0=f ∧ e.map g0=g := by
    obtain ⟨a,ap,aK⟩ := fg
    obtain ⟨b,bK,eq⟩ := (e.full K' a).mp aK
    obtain ⟨f0,g0,pair,fe,ge⟩ := image_kpair_pull_l K ZE.1 e.map e.inj e.full (eq.symm ▸ ap)
    exact ⟨f0,g0,⟨b,pair,bK⟩,fe,ge⟩
  obtainₛ (point) F,ff,fr := ⟪a ∈ C ↦ u ∈ Γ | ∃ f g,rd_entry0_sat_l(f,a,Q) ∧
    rd_entry0_sat_l(f,g,K₀) ∧ rd_entry0_sat_l(g,u,L)⟫ using JE
  case value =>
    intro a ac
    obtain ⟨f,g,u,fx,fa,fg,gu,uΓ⟩ := choose a ac
    refine ⟨u,uΓ,⟨e.map f,e.map g,fa,(ent f g).mp fg,gu⟩,?_⟩
    rintro v ⟨f',g',fa',fg',gv⟩
    obtain ⟨f0,g0,fg0,rfl,rfl⟩ := pull fg'
    obtain ⟨p,ph,agree⟩ := (quo.eq_read f f0 a a fa fa').mp rfl
    exact (ord.eq_read g g0 u v gu gv).mpr ⟨p,ph,eq_on fg fg0 ph agree⟩
  refine ⟨F,ff,?_⟩
  intro a b u v ab au bv
  obtain ⟨_,f,g,fa,fg,gu⟩ := (fr a u).mp au
  obtain ⟨_,f',g',f'b,f'g',g'v⟩ := (fr b v).mp bv
  obtain ⟨f0,g0,fg0,rfl,rfl⟩ := pull fg
  obtain ⟨f1,g1,fg1,rfl,rfl⟩ := pull f'g'
  obtain ⟨p,ph,hit⟩ := (quo.mem_read f0 f1 a b fa f'b).mp ab
  exact (ord.lt_read g0 g1 u v gu g'v).mpr ⟨p,ph,lt_on fg0 fg1 ph hit⟩
#print axioms factor_quotient_rank
end UltimateL.RouteCol
