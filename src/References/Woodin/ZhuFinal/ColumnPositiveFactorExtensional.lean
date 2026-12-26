import ColumnFactorDiscord
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

theorem positive_factor_extensional (e : FullMap M E) {w R S V F X P L o : M.Domain}
    {H Q C T : E.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y)
    (quo : PositiveFactorQuotient ZE e (e.map X) H Q C T) :
    ∀ a b,E.mem a C → E.mem b C → (∀ c,E.mem c C → (Rd_entry_d c a T ↔ Rd_entry_d c b T)) → a=b := by
  intro a b ac bc same
  obtain ⟨f,fx,fa⟩ := quo.onto a ac
  obtain ⟨g,gx,gb⟩ := quo.onto b bc
  obtain ⟨f0,fx0,rfl⟩ := (e.full X f).mp fx
  obtain ⟨g0,gx0,rfl⟩ := (e.full X g).mp gx
  have ff := fn0_function_l K ((secs f0).mp fx0).1
  have gf := fn0_function_l K ((secs g0).mp gx0).1
  obtainₛ A,ar := ⟪x ∈ R | ∃ v,rd_entry0_sat_l(x,v,f0) ∧ rd_entry0_sat_l(x,v,g0)⟫
  rcases positive_generic_decides Z real pc order gen (A:=A) with ⟨p,ph,pa⟩|⟨p,ph,pn⟩
  · exact (quo.eq_read f0 g0 a b fa gb).mpr ⟨p,ph,fun x xp=>((ar x).mp (pa x xp)).2⟩
  · obtain ⟨h,hX,discord⟩ := factor_discord_section Z real ord secs car trans ffam fx0 gx0
    have hf := fn0_function_l K ((secs h).mp hX).1
    obtain ⟨c,cc,hc⟩ := quo.proj.2.2 (e.map h) (e.mem.mpr hX)
    obtainₛ B,br := ⟪x ∈ R | ∃ y z,rd_entry0_sat_l(x,y,h) ∧ rd_entry0_sat_l(x,z,f0) ∧ y ∈ z⟫
    have loc {x} (xr : M.mem x R) (xp : M.mem x p) :
        ∃ u v y,Rd_entry_d x u f0 ∧ Rd_entry_d x v g0 ∧ Rd_entry_d x y h ∧
        ((M.mem y u ∧ ¬ M.mem y v) ∨ (M.mem y v ∧ ¬ M.mem y u)) := by
      obtain ⟨u,uV,xu⟩ := ff.2.2 x xr
      obtain ⟨v,vV,xv⟩ := gf.2.2 x xr
      obtain ⟨y,yV,xy⟩ := hf.2.2 x xr
      have ne : u≠v := fun eq=>pn x xp ((ar x).mpr ⟨xr,u,xu,eq.symm ▸ xv⟩)
      exact ⟨u,v,y,xu,xv,xy,discord x u v y xu xv xy ne⟩
    have eq := (quo.mem_read h f0 c a hc fa).symm.trans ((same c cc).trans (quo.mem_read h g0 c b hc gb))
    rcases positive_generic_decides Z real pc order gen (A:=B) with ⟨q,qh,qb⟩|⟨q,qh,qn⟩
    · have left := eq.mp ⟨q,qh,fun x xq=>((br x).mp (qb x xq)).2⟩
      obtain ⟨v,vh,vr⟩ := left
      obtain ⟨r,rh,rp,rq⟩ := gen.directed p q ph qh
      obtain ⟨t,th,tr,tv⟩ := gen.directed r v rh vh
      obtain ⟨z,_,zw⟩ := real.1.1.1
      obtain ⟨x,xf,_⟩ := fn0_constant_l K (A:=w) zw
      obtain ⟨y,yr,yt,_⟩ := ((pc t).mp (gen.proper t th).1).2 x ((real.2 x).mpr (fn0_function_l K xf))
      have yR := ((pc t).mp (gen.proper t th).1).1 y yt
      have y_r := ((order t r).mp tr).2.2 y yt
      obtain ⟨a0,b0,u,ya,yb,yu,dis⟩ := loc yR (((order r p).mp rp).2.2 y y_r)
      obtain ⟨u',a',yu',ya',ua⟩ := ((br y).mp (qb y (((order r q).mp rq).2.2 y y_r))).2
      obtain ⟨u'',b',yu'',yb',ub⟩ := vr y (((order t v).mp tv).2.2 y yt)
      have au : M.mem u a0 := hf.1.2 y u' u yu' yu ▸ ff.1.2 y a' a0 ya' ya ▸ ua
      have bu : M.mem u b0 := hf.1.2 y u'' u yu'' yu ▸ gf.1.2 y b' b0 yb' yb ▸ ub
      exact (dis.elim (fun z=>z.2 bu) (fun z=>z.2 au)).elim
    · obtain ⟨r,rh,rp,rq⟩ := gen.directed p q ph qh
      have right : ∃ v,E.mem (e.map v) H ∧ GroundMemOn h g0 v := by
        refine ⟨r,rh,?_⟩
        intro x xr
        have xx := ((pc r).mp (gen.proper r rh).1).1 x xr
        obtain ⟨a0,b0,u,xa,xb,xu,dis⟩ := loc xx (((order r p).mp rp).2.2 x xr)
        have no : ¬ M.mem u a0 := fun yes=>qn x (((order r q).mp rq).2.2 x xr) ((br x).mpr ⟨xx,u,a0,xu,xa,yes⟩)
        exact ⟨u,b0,xu,xb,(dis.resolve_left (fun h=>no h.1)).1⟩
      obtain ⟨v,vh,vl⟩ := eq.mpr right
      obtain ⟨t,th,tq,tv⟩ := gen.directed q v qh vh
      obtain ⟨z,_,zw⟩ := real.1.1.1
      obtain ⟨x,xf,_⟩ := fn0_constant_l K (A:=w) zw
      obtain ⟨y,yr,yt,_⟩ := ((pc t).mp (gen.proper t th).1).2 x ((real.2 x).mpr (fn0_function_l K xf))
      exact (qn y (((order t q).mp tq).2.2 y yt) ((br y).mpr ⟨yr,vl y (((order t v).mp tv).2.2 y yt)⟩)).elim
#print axioms positive_factor_extensional
end UltimateL.RouteCol
