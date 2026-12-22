import UltimateL_WoodinGHLimitRud

/-! Literal set-theoretic real seed data inside a rudimentarily closed carrier. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.SetTheory.Internal
open UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Once the literal real transitive closure is present, the actual
paired seed of any subset of reals is recovered by two rudimentary
insertions. No arbitrary transitive closure inside a weak model is
assumed. -/
theorem gh_rud_closed_real_seed {Y R A D : M.Domain}
    (rud : Rd_closed_d Y) (tR : Tc_d (M := M) R D)
    (rY : M.mem R Y) (aY : M.mem A Y) (dY : M.mem D Y)
    (sub : M.MemberSubset A R) :
    ∃ S, M.mem S Y ∧ UltimateL.Intro.Seed (M := M) A R S := by
  let k := ZF.modelsKP Z
  obtain ⟨p,pY,pp⟩ := rud.exists_l k .pair aY rY aY
  obtain ⟨V,vY,hV⟩ := rd_insert_closed_l k rud dY aY
  obtain ⟨S,sY,hS⟩ := rd_insert_closed_l k rud vY pY
  have pair : Pair_d M p A R := pp
  have hit x : M.mem x S ↔ (M.mem x D ∨ x = A) ∨ x = p := (hS x).trans (or_congr (hV x) Iff.rfl)
  have trS : M.TransitiveSet S := by
    intro x hx y hy
    apply (hit y).mpr
    rcases (hit x).mp hx with (hxD|rfl)|rfl
    · exact .inl (.inl (tR.1 x hxD y hy))
    · exact .inl (.inl (tR.1 R tR.2.1 y (sub y hy)))
    · exact ((pair y).mp hy).elim (fun eq => .inl (.inr eq))
        (fun eq => .inl (.inl (eq.symm ▸ tR.2.1)))
  have pS := (hit p).mpr (.inr rfl)
  refine ⟨S,sY,p,pair,trS,pS,?_⟩
  intro U trU pU x xS
  have ru := trU p pU R ((pair R).mpr (.inr rfl))
  have au := trU p pU A ((pair A).mpr (.inl rfl))
  rcases (hit x).mp xS with (xD|rfl)|rfl
  · exact tR.2.2 U trU ru x xD
  · exact au
  · exact pU


/-- The true transitive closure of the internal Baire space is obtained
by three unions of its literal Kuratowski function graphs, followed by
finite unions and insertion. Thus it lies in every rud-closed set
containing the real space, with no transitive-closure premise on it. -/
theorem gh_rud_closed_real_core {ω R Y : M.Domain}
    (real : Baire_d I ω R) (rud : Rd_closed_d Y) (rY : M.mem R Y) :
    ∃ D, M.mem D Y ∧ M.mem ω Y ∧ Tc_d (M := M) R D := by
  let k := ZF.modelsKP Z
  obtain ⟨P,pY,pU⟩ := rud.exists_l k .union rY rY rY
  obtain ⟨Q,qY,qU⟩ := rud.exists_l k .union pY pY pY
  obtain ⟨V,vY,vU⟩ := rud.exists_l k .union qY qY qY
  have Pv p : M.mem p P ↔ ∃ x, M.mem x R ∧ M.mem p x := pU p
  have Qv q : M.mem q Q ↔ ∃ p, M.mem p P ∧ M.mem q p := qU q
  have Vv v : M.mem v V ↔ ∃ q, M.mem q Q ∧ M.mem v q := vU v
  have vEq : V = ω := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zv
      obtain ⟨q,qQ,zq⟩ := (Vv z).mp zv
      obtain ⟨p,pP,qp⟩ := (Qv q).mp qQ
      obtain ⟨x,xR,px⟩ := (Pv p).mp pP
      have xF := (real.2 x).mp xR
      obtain ⟨n,m,nm⟩ := xF.1.1 p px
      have pNm : KPair_d M p n m := nm
      have nz := (kpair_union_l M pNm z).mp ⟨q,qp,zq⟩
      exact nz.elim (fun eq => eq.symm ▸ xF.input_mem_of_pairMember ⟨p,nm,px⟩)
        (fun eq => eq.symm ▸ xF.output_mem_of_pairMember ⟨p,nm,px⟩)
    · intro zw
      obtain ⟨x,xR⟩ := baire_nonempty_l I Z real
      obtain ⟨m,_,p,pm,px⟩ := ((real.2 x).mp xR).2.2 z zw
      have pZm : KPair_d M p z m := pm
      obtain ⟨q,qp,zq⟩ := (kpair_union_l M pZm z).mpr (.inl rfl)
      exact (Vv z).mpr ⟨q,(Qv q).mpr ⟨p,(Pv p).mpr ⟨x,xR,px⟩,qp⟩,zq⟩
  obtain ⟨U,uY,hU⟩ := rud.union_l k rY pY
  obtain ⟨W,wY,hW⟩ := rud.union_l k uY qY
  obtain ⟨E,eY,hE⟩ := rud.union_l k wY vY
  obtain ⟨D,dY,hD⟩ := rd_insert_closed_l k rud eY rY
  have hit x : M.mem x D ↔ (((M.mem x R ∨ M.mem x P) ∨ M.mem x Q) ∨ M.mem x ω) ∨ x = R := by
    rw [hD,hE,hW,hU,vEq]
  have trD : M.TransitiveSet D := by
    intro x hx y hy
    apply (hit y).mpr
    rcases (hit x).mp hx with (((xR | xP) | xQ) | xω) | rfl
    · exact .inl (.inl (.inl (.inr ((Pv y).mpr ⟨x,xR,hy⟩))))
    · exact .inl (.inl (.inr ((Qv y).mpr ⟨x,xP,hy⟩)))
    · exact .inl (.inr (vEq ▸ (Vv y).mpr ⟨x,xQ,hy⟩))
    · exact .inl (.inr (real.1.transitive k x xω y hy))
    · exact .inl (.inl (.inl (.inl hy)))
  refine ⟨D,dY,vEq ▸ vY,trD,(hit R).mpr (.inr rfl),?_⟩
  intro A tA rA x xD
  have rsub : M.MemberSubset R A := tA R rA
  have psub : M.MemberSubset P A := fun p pp => by
    obtain ⟨u,uR,pu⟩ := (Pv p).mp pp
    exact tA u (rsub u uR) p pu
  have qsub : M.MemberSubset Q A := fun q qq => by
    obtain ⟨p,pp,qp⟩ := (Qv q).mp qq
    exact tA p (psub p pp) q qp
  rcases (hit x).mp xD with (((xr | xp) | xq) | xω) | rfl
  · exact rsub x xr
  · exact psub x xp
  · exact qsub x xq
  · obtain ⟨q,qQ,xq⟩ := (Vv x).mp (vEq.symm ▸ xω)
    exact tA q (qsub q qQ) x xq
  · exact rA

end UltimateL.Intro.Remark44.Bounded
