import UBPointedPerfect
import UBMaximalGenericRank
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

/-- A genuine internal omega-indexed cover of a positive set has a
positive member. The cover may be noninvariant on individual reals;
we apply cone completeness to its exact degree saturation. -/
theorem vp_positive_countable_cover {w R S B F : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset B R) (positive : RelPositive R S B)
    (cover : ∀ x,M.mem x B → ∃ i,M.mem i w ∧ Rd_entry_d x i F) :
    ∃ i,M.mem i w ∧ ∃ C,M.MemberSubset C B ∧ RelPositive R S C ∧
      ∀ x,M.mem x C → Rd_entry_d x i F := by
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨U,law⟩ := relative_martin_exists Z R S D
  have ultra := relative_martin_maximal Z real ad space law
  have cc := relative_martin_complete Z real dc space law
  obtainₛ A,ar := ⟪d ∈ D | ∃ x ∈ B,RelDegree(R,S,x,d)⟫
  obtainₛ C,cr := ⟪d ∈ D | d ∉ A⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  have au : M.mem A U := by
    rcases maximal_decides_d K pow ultra (fun d da=>((ar d).mp da).1) cr with au|cu
    · exact au
    · obtain ⟨_,c,cr',cone⟩ := (law C).mp cu
      obtain ⟨x,xr,xB,cx⟩ := positive c cr'
      obtain ⟨d,deg⟩ := relative_degree Z R S x
      exact (((cr d).mp (cone x xr d cx deg)).2
        ((ar d).mpr ⟨(space d).mpr ⟨x,xr,deg⟩,x,xB,deg⟩)).elim
  obtainₛ V,uv := ⟪D ∪ w⟫
  obtainₛ Q,_rel,qr := ⟪d,i ∈ V | ∃ x ∈ B,RelDegree(R,S,x,d) ∧ rd_entry0_sat_l(x,i,F)⟫ using J
  have qs d (da : M.mem d A) : ∃ i,M.mem i w ∧ Rd_entry_d d i Q := by
    obtain ⟨dd,x,xB,deg⟩ := (ar d).mp da
    obtain ⟨i,iw,xi⟩ := cover x xB
    exact ⟨i,iw,(qr d i).mpr ⟨(uv d).mpr (.inl dd),(uv i).mpr (.inr iw),x,xB,deg,xi⟩⟩
  obtain ⟨i,iw,E,eu,hit⟩ := gh_stable_digit Z ultra cc au qs
  obtainₛ B',br := ⟪x ∈ B | rd_entry0_sat_l(x,i,F)⟫
  refine ⟨i,iw,B',fun x xb=>((br x).mp xb).1,?_,fun x xb=>((br x).mp xb).2⟩
  intro c cc'
  obtain ⟨_,b,br',cone⟩ := (law E).mp eu
  obtain ⟨p,pr,cp,bp⟩ := rel_le_canonical_pair Z (S:=S) real cc' br'
  obtain ⟨d,deg⟩ := relative_degree Z R S p
  obtain ⟨_,_,x,xB,xd,xi⟩ := (qr d i).mp (hit d (cone p pr d bp deg))
  have xr := sub x xB
  have px := ((relative_degree_eq Z pr xr deg xd).mp rfl).1
  exact ⟨x,xr,(br x).mpr ⟨xB,xi⟩,rel_le_trans Z cp px⟩

theorem vp_positive_digit {w R S B n : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset B R) (positive : RelPositive R S B) (nw : M.mem n w) :
    ∃ v,M.mem v w ∧ ∃ C,M.MemberSubset C B ∧ RelPositive R S C ∧
      ∀ x,M.mem x C → Rd_entry_d n v x := by
  obtainₛ V,uv := ⟪R ∪ w⟫
  obtainₛ F,_rel,fr := ⟪x,v ∈ V | rd_entry0_sat_l(n,v,x)⟫ using J
  obtain ⟨v,vw,C,cb,cp,cv⟩ := vp_positive_countable_cover Z real ad dc sub positive
    (F:=F) (fun x xb=>by
      obtain ⟨v,vw,nv⟩ := ((real.2 x).mp (sub x xb)).2.2 n nw
      exact ⟨v,vw,(fr x v).mpr ⟨(uv x).mpr (.inl (sub x xb)),(uv v).mpr (.inr vw),nv⟩⟩)
  exact ⟨v,vw,C,cb,cp,fun x xc=>((fr x v).mp (cv x xc)).2.2⟩

theorem vp_generic_digit {w R S P L n : M.Domain} {G : M.Domain → Prop}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (nw : M.mem n w)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G) :
    ∃ v,M.mem v w ∧ ∃ p,G p ∧ ∀ x,M.mem x p → Rd_entry_d n v x := by
  obtainₛ D,dr := ⟪p ∈ P | ∃ v ∈ w,∀ x ∈ p,rd_entry0_sat_l(n,v,x)⟫
  obtain ⟨b,bg⟩ := gen.inhabited
  have dense : Dense_d M P L P (fun p=>M.mem p D) b := by
    intro q qb
    obtain ⟨v,vw,p,pq,pp,hit⟩ := vp_positive_digit Z real ad dc
      ((pc q).mp qb.1).1 ((pc q).mp qb.1).2 nw
    have pP := (pc p).mpr ⟨fun x xp=>((pc q).mp qb.1).1 x (pq x xp),pp⟩
    exact ⟨p,⟨pP,fun e=>KP.mem_irrefl_d K P (e ▸ pP),(order p q).mpr ⟨pP,qb.1,pq⟩⟩,
      (dr p).mpr ⟨pP,v,vw,hit⟩⟩
  obtain ⟨p,pg,pd⟩ := gen.meets b bg D dense
  obtain ⟨_,v,vw,hit⟩ := (dr p).mp pd
  exact ⟨v,vw,p,pg,hit⟩

variable {E : Structure.{0}} (ZE : E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE

/-- The actual generic real in the extension is an internal function
with exactly the digits decided by members of the positive generic. -/
theorem vp_positive_generic_real (e : FullMap M E) {w R S P L : M.Domain} {H : E.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (hsub : E.MemberSubset H (e.map P))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H)) :
    ∃ r,E.IsSetFunctionFromTo JE r (e.map w) (e.map w) ∧
      ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
        ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x := by
  let w' := e.map w
  have ent n v x : Rd_entry_d n v x ↔ Rd_entry_d (e.map n) (e.map v) (e.map x) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 n v x
  have inhab {p} (pp : M.mem p P) : ∃ x,M.mem x R ∧ M.mem x p := by
    obtain ⟨z,_,zw⟩ := real.1.1.1
    obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
    obtain ⟨x,xr,xp,_⟩ := ((pc p).mp pp).2 c ((real.2 c).mpr (fn0_function_l K cf))
    exact ⟨x,xr,xp⟩
  have vote {n v p : M.Domain} :
      (∀ x,M.mem x p → Rd_entry_d n v x) ↔
      (∀ x,E.mem x (e.map p) → Rd_entry_d (e.map n) (e.map v) x) := by
    constructor
    · intro law x xp
      obtain ⟨x0,x0p,rfl⟩ := (e.full p x).mp xp
      exact (ent n v x0).mp (law x0 x0p)
    · intro law x xp
      exact (ent n v x).mpr (law (e.map x) (e.mem.mpr xp))
  obtainₛ (point) r,rf,read := ⟪n ∈ w' ↦ v ∈ w' | ∃ p ∈ H,∀ x ∈ p,rd_entry0_sat_l(n,v,x)⟫ using JE
  case value =>
    intro n nw
    obtain ⟨n0,n0w,en⟩ := (e.full w n).mp nw
    subst n
    obtain ⟨v,vw,p,ph,hit⟩ := vp_generic_digit Z real ad dc n0w pc order gen
    refine ⟨e.map v,e.mem.mpr vw,⟨e.map p,ph,vote.mp hit⟩,?_⟩
    rintro u ⟨q,qh,qhit⟩
    obtain ⟨q0,q0P,eq⟩ := (e.full P q).mp (hsub q qh)
    subst q
    obtain ⟨s,sh,sp,sq⟩ := gen.directed p q0 ph qh
    obtain ⟨x,xr,xs⟩ := inhab (gen.proper s sh).1
    have oldv := (ent n0 v x).mp (hit x (((order s p).mp sp).2.2 x xs))
    have newu := qhit (e.map x) (e.mem.mpr (((order s q0).mp sq).2.2 x xs))
    have f := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ((real.2 x).mp xr)
    exact f.1.2 _ _ _ oldv newu
  refine ⟨r,rf,?_⟩
  intro n v
  refine (read _ _).trans ?_
  constructor
  · rintro ⟨nw,p,ph,law⟩
    obtain ⟨p0,p0P,rfl⟩ := (e.full P p).mp (hsub p ph)
    exact ⟨e.mem.mp nw,p0,ph,vote.mpr law⟩
  · rintro ⟨nw,p,ph,law⟩
    exact ⟨e.mem.mpr nw,e.map p,ph,vote.mp law⟩

#print axioms vp_positive_countable_cover
#print axioms vp_positive_generic_real
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
