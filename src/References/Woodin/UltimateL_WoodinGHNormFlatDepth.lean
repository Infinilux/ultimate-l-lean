import UltimateL_WoodinGHNormFlatFamilySeed

/-! A flat family-of-real-sets seed contains no four-edge membership
chain starting at an element of the seed and ending at a real. The base
contains all Baire reals but none of their proper descendants is a real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem notTwo {w R r : M.Domain} (real : Baire_d J w R) (rr : M.mem r R) (a b : M.Domain) :
    ¬ (∀ q, M.mem q r → q=a ∨ q=b) := by
  intro small
  obtain ⟨i,_,iw⟩ := real.1.1.1
  obtain ⟨j,sj,jw⟩ := real.1.1.2 i iw
  obtain ⟨k,sk,kw⟩ := real.1.1.2 j jw
  have ij := sj.predecessor_mem
  have jk := sk.predecessor_mem
  have ik := (real.1.isOrdinal K).mem kw |>.transitive j jk i ij
  have fi := fn0_of_function_l K ((real.2 r).mp rr)
  obtain ⟨s,_,p,ip,pr⟩ := fi.2.1 i iw
  obtain ⟨u,_,q,jq,qr⟩ := fi.2.1 j jw
  obtain ⟨v,_,l,kl,lr⟩ := fi.2.1 k kw
  have pq : p≠q := fun e => KP.mem_irrefl_d K j ((J.injective (e ▸ ip) jq).1 ▸ ij)
  have ql : q≠l := fun e => KP.mem_irrefl_d K k ((J.injective (e ▸ jq) kl).1 ▸ jk)
  have pl : p≠l := fun e => KP.mem_irrefl_d K k ((J.injective (e ▸ ip) kl).1 ▸ ik)
  rcases small p pr with h|h <;> rcases small q qr with h'|h' <;> rcases small l lr with h''|h'' <;> first | exact pq (h.trans h'.symm) | exact ql (h'.trans h''.symm) | exact pl (h.trans h''.symm)

private theorem notOrdinal {w R r : M.Domain} (real : Baire_d J w R) (rr : M.mem r R) : ¬ M.IsOrdinal r := by
  intro ord
  obtain ⟨i,ei,iw⟩ := real.1.1.1
  have f := fn0_of_function_l K ((real.2 r).mp rr)
  obtain ⟨_,_,p,_,pr⟩ := f.2.1 i iw
  have ir := ord.empty_mem_of_nonempty K ⟨p,pr⟩ ei
  obtain ⟨_,_,_,_,v,u,_,_,pair⟩ := f.1 i ir
  exact ei v ((pair v).mpr (.inl rfl))

private def trail (M : Structure.{0}) : Nat → M.Domain → M.Domain → Prop
  | 0,a,b => a=b
  | n+1,a,b => ∃ v, M.mem v a ∧ trail M n v b

private theorem natTrail {w : M.Domain} (ow : M.IsOrdinal w) {z q : M.Domain} (qw : M.mem q w)
    (n : Nat) (path : trail M n q z) : M.mem z w := by
  induction n generalizing q with
  | zero => exact (show q=z from path) ▸ qw
  | succ n ih => obtain ⟨a,aq,h⟩ := path; exact ih (ow.transitive q qw a aq) h

private theorem realTrail {w R r z : M.Domain} (real : Baire_d J w R) (rr : M.mem r R) (zr : M.mem z R)
    (n : Nat) (path : trail M (n+1) r z) : False := by
  obtain ⟨p,pr,next⟩ := path
  obtain ⟨i,iw,j,jw,pair⟩ := (fn0_of_function_l K ((real.2 r).mp rr)).1 p pr
  obtain ⟨a,b,aa,bb,pp⟩ := pair
  cases n with
  | zero => obtain rfl : p=z := next; exact notTwo Z real zr a b (fun u up => (pp u).mp up)
  | succ n =>
    obtain ⟨v,vp,more⟩ := next
    cases n with
    | zero =>
      obtain rfl : v=z := more
      rcases (pp v).mp vp with rfl|rfl
      · exact notTwo Z real zr i i (fun q hq => .inl ((aa q).mp hq))
      · exact notTwo Z real zr i j (fun q hq => (bb q).mp hq)
    | succ n =>
      obtain ⟨k,kv,last⟩ := more
      have kw : M.mem k w := by
        rcases (pp v).mp vp with rfl|rfl
        · exact ((aa k).mp kv).symm ▸ iw
        · exact ((bb k).mp kv).elim (fun e => e.symm ▸ iw) (fun e => e.symm ▸ jw)
      exact notOrdinal Z real zr ((real.1.isOrdinal K).mem (natTrail (real.1.isOrdinal K) kw n last))

include Z in
theorem gh_norm_flat_no_four_edges {w R P S z Y o p F : M.Domain}
    (real : Baire_d J w R) (family : ∀ A, M.mem A P → M.MemberSubset A R)
    (seed : Seed (M:=M) P R S) (zr : M.mem z R) (zy : M.mem z Y)
    (yo : M.mem Y o) (op : M.mem o p) (pf : M.mem p F) (fs : M.mem F S) : False := by
  obtain ⟨_,q,_,_,_,pair,reach⟩ := (gh_norm_flat_seed_exact Z real family).mpr seed
  have chain : trail M 4 F z := ⟨p,pf,o,op,Y,yo,z,zy,rfl⟩
  have short (x) (xr : M.mem x R) (n) := realTrail Z real xr zr n
  rcases reach F fs with fq|fp|FP|reach
  · obtain rfl := (gh_norm_obj_eq Z).mp fq
    rcases (pair p pf) with pp|pr
    · have pp' := (gh_norm_obj_eq Z).mp pp; subst p
      exact short Y (family o op Y yo) 0 ⟨z,zy,rfl⟩
    · have pr' := (gh_norm_obj_eq Z).mp pr; subst p
      exact short o op 1 ⟨Y,yo,z,zy,rfl⟩
  · obtain rfl := (gh_norm_obj_eq Z).mp fp
    exact short o (family p pf o op) 1 ⟨Y,yo,z,zy,rfl⟩
  · exact short p (family F FP p pf) 2 ⟨o,op,Y,yo,z,zy,rfl⟩
  · simp only [GhNormRealReach4,gh_norm_obj_eq Z] at reach
    rcases reach with rfl|⟨r,rr,rfl|⟨a,ar,rfl|⟨b,ba,rfl|⟨v,vb,rfl⟩⟩⟩⟩
    · exact short p pf 2 ⟨o,op,Y,yo,z,zy,rfl⟩
    · exact short _ rr 3 chain
    · exact short r rr 4 ⟨_,ar,chain⟩
    · exact short r rr 5 ⟨a,ar,_,ba,chain⟩
    · exact short r rr 6 ⟨a,ar,b,ba,_,vb,chain⟩

#print axioms gh_norm_flat_no_four_edges
end UltimateL.Intro.RankMarker
