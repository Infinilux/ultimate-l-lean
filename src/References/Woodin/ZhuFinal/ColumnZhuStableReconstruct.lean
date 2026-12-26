import ColumnZhuStableBitSet
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

/-- True evidence from a joint generic through a particular condition.
The entire candidate exists in the target generic extension and reads
the specified literal old bits. No ground old trace is assumed. -/
structure ZhuJointTrace (φ:Formula 1 4) (P L τ a β R q:M.Domain)
    (S:M.Domain→Prop) where
  G:M.Domain→Prop
  gen:Generic_d M P L P G
  hit:G q
  e:FullMap M (extension_l M Z P L P G)
  ground:∀x,Gval_d M P L P G x (e.map x)
  u:(extension_l M Z P L P G).Domain
  uv:Qval_d M P L P G τ u
  X:(extension_l M Z P L P G).Domain
  sub:(extension_l M Z P L P G).MemberSubset X (e.map R)
  truth:Formula.satisfies
    (⟨fun i=>[e.map β,X,e.map a,u].get i,fun _=>e.map P⟩:
      Env (extension_l M Z P L P G) 4) φ
  read:∀r,M.mem r R→((extension_l M Z P L P G).mem (e.map r) X↔S r)
  unique:∀Y:(extension_l M Z P L P G).Domain,
    Formula.satisfies
      (⟨fun i=>[e.map β,Y,e.map a,u].get i,fun _=>e.map P⟩:
        Env (extension_l M Z P L P G) 4) φ→Y=X

include Z in
theorem zhu_stable_joint_bit (φ:Formula 1 4)(cl:φ.FreeClosed)
    {P L b p τ a β R:M.Domain}(O:Cond_order_d M P L P)
    (bp:M.mem b P)(pp:M.mem p P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (nt:Name_d M P τ)(S:M.Domain→Prop)
    (supply:∀q,Below_d M P L P q p→Nonempty (ZhuJointTrace Z φ P L τ a β R q S))
    {r:M.Domain}(rr:M.mem r R):
    ZhuStableForce (stableBitFormula φ) P L b p τ a β r↔S r:=by
  constructor
  · intro forced
    obtain ⟨v⟩:=supply p ⟨pp,fun eq=>KP.mem_irrefl_d K P (eq▸pp),O.refl p pp⟩
    have bg:=v.gen.upward p b v.hit bp (top p pp)
    have truth:=zhu_stable_force_truth Z _ (stableBitFormula_closed φ cl) O v.gen bg v.hit
      v.e v.ground v.uv forced
    obtain ⟨Y,yes,mem⟩:=(stableBitFormula_read φ _).mp truth
    have eq:=v.unique Y yes
    exact (v.read r rr).mp (eq▸mem)
  · intro sr
    apply zhu_stable_force_from_joint Z _ (stableBitFormula_closed φ cl) O bp pp top nt
    intro q qp
    obtain ⟨v⟩:=supply q qp
    refine ⟨v.G,v.gen,v.hit,v.e,v.ground,v.u,v.uv,(stableBitFormula_read φ _).mpr ?_⟩
    exact ⟨v.X,v.truth,(v.read r rr).mpr sr⟩

include Z in
/-- Reconstruct the stable ground whole trace from actual joint
generics. The original trace is given only as external old-real bits S.
This is the exact no-presumed-old-E step of stable-named reflection. -/
theorem zhu_stable_reconstruct (φ:Formula 1 4)(cl:φ.FreeClosed)
    {P L b p τ a β R:M.Domain}(O:Cond_order_d M P L P)
    (bp:M.mem b P)(pp:M.mem p P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (nt:Name_d M P τ)(S:M.Domain→Prop)
    (supply:∀q,Below_d M P L P q p→Nonempty (ZhuJointTrace Z φ P L τ a β R q S)):
    ∃E,M.MemberSubset E R∧(∀r,M.mem r E↔M.mem r R∧S r)∧
      ZhuStableForce φ P L b p τ a β E:=by
  obtain ⟨E,es,er⟩ := zhu_stable_forced_bit_set Z φ cl (P := P) (L := L) (b := b) (p := p) (τ := τ) (a := a) (β := β) (R := R)
  have read r:M.mem r E↔M.mem r R∧S r:=(er r).trans
    (and_congr_right (fun rr=>zhu_stable_joint_bit Z φ cl O bp pp top nt S supply rr))
  refine ⟨E,es,read,?_⟩
  apply zhu_stable_force_from_joint Z φ cl O bp pp top nt
  intro q qp
  obtain ⟨v⟩:=supply q qp
  let W:=preserves_zf_l O Z v.gen
  have eq:v.e.map E=v.X:=by
    apply W.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨r,re,ry⟩:=(v.e.full E y).mp hy
      exact ry▸(v.read r (es r re)).mpr ((read r).mp re).2
    · intro hy
      obtain ⟨r,rr,ry⟩:=(v.e.full R y).mp (v.sub y hy)
      exact ry▸v.e.mem.mpr ((read r).mpr ⟨rr,(v.read r rr).mp (ry.symm▸hy)⟩)
  exact ⟨v.G,v.gen,v.hit,v.e,v.ground,v.u,v.uv,eq.symm▸v.truth⟩

#print axioms zhu_stable_joint_bit
#print axioms zhu_stable_reconstruct
end UltimateL.RouteCol
