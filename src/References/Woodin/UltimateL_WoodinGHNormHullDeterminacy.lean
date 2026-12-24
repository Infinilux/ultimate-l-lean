import UltimateL_WoodinGHNormHullTerms

/-! Independently verified finite computation certificates for one real
term cannot disagree. A purported disagreement of least *internal* rank
in the first certificate yields a disagreement at a lower child. Neither
certificate is required to be externally finite or uniquely ordered. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1000000

private set_predicate DagConflict / dagConflict_m (w R D P E F l) in M using Z.1 :=
  ⟪∃ k ∈ w, ∃ r ∈ R, ∃ a ∈ D, ∃ b ∈ D, GhNormDagNode(P,E,l,r,a) ∧ GhNormDagNode(P,F,k,r,b) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(a,b)⟫

namespace GhNormTermData
variable {P : GhNormTermData M}

theorem read_unique (ok : P.Correct Z) {E F l k r a b : M.Domain} (ev : P.Valid E) (fv : P.Valid F)
    (lw : M.mem l P.w) (kw : M.mem k P.w) (rr : M.mem r P.reals) (ad : M.mem a P.base) (bd : M.mem b P.base)
    (en : P.Node E l r a) (fn : P.Node F k r b) : a=b := by
  let w := P.w; let R := P.reals; let D := P.base; let axes := P.namePairs
  obtainₛ Bad,read := ⟪h ∈ w | DagConflict(w,R,D,axes,E,F,h)⟫
  apply Classical.byContradiction
  intro diff
  have lb := (read l).mpr ⟨lw,k,kw,r,rr,a,ad,b,bd,en,fn,diff⟩
  obtain ⟨h,hb,least⟩ := KP.mem_minimal_exists_d K ⟨l,lb⟩
  obtain ⟨hw,j,jw,s,sr,x,xd,y,yd,lx,ry,neq⟩ := (read h).mp hb
  apply neq
  have prev {i i' t u v} (ih : M.mem i h) (iw' : M.mem i' P.w) (tr : M.mem t P.reals)
      (ud : M.mem u P.base) (vd : M.mem v P.base) (iu : P.Node E i t u) (iv : P.Node F i' t v) : u=v := by
    apply Classical.byContradiction
    intro ne
    exact least i ((read i).mpr ⟨ok.real.1.transitive K h hw i ih,i',iw',t,tr,u,ud,v,vd,iu,iv,ne⟩) ih
  rcases ev h hw s sr x xd lx with ⟨xt,u,ur,su,ux⟩|⟨i,iw,a',ar,b',br,old,j₁,jh₁,j₂,jh₂,
      a₁,ad₁,a₂,ad₂,ea₁,ea₂,ap⟩
  · rcases fv j jw s sr y yd ry with ⟨yt,v,vr,sv,vy⟩|⟨_,_,_,_,_,_,fork,_⟩
    · obtain ⟨_,rfl⟩ := pair_inj Z ok ok.left ur ok.left vr su sv
      exact ok.names.unique Z ur xt yt ux vy
    · exact (no_leaf_fork Z ok ur su fork).elim
  · rcases fv j jw s sr y yd ry with ⟨_,v,vr,sv,_⟩|⟨i',_,c',cr,d',dr,new',
        j₃,jj₃,j₄,jj₄,b₁,bd₁,b₂,bd₂,eb₁,eb₂,bp⟩
    · exact (no_leaf_fork Z ok vr sv old).elim
    · obtain ⟨rfl,rfl,rfl⟩ := fork_inj Z ok ar br cr dr old new'
      obtain rfl := prev jh₁ (ok.real.1.transitive K j jw j₃ jj₃) ar ad₁ bd₁ ea₁ eb₁
      obtain rfl := prev jh₂ (ok.real.1.transitive K j jw j₄ jj₄) br ad₂ bd₂ ea₂ eb₂
      exact ok.single i a₁ a₂ x y iw ad₁ ad₂ xd yd ap bp

include Z in
theorem node_iff {E l r y p t : M.Domain} (pp : M.mem p P.namePairs)
    (pc : KPair_d M p r y) (tc : KPair_d M t l p) : P.Node E l r y ↔ M.mem t E := by
  constructor
  · rintro ⟨p',_,t',te,pc',tc'⟩
    obtain rfl := J.unique pc pc'
    exact J.unique tc tc' ▸ te
  · intro te
    exact ⟨p,pp,t,te,pc,tc⟩

include Z in
theorem node_index {E l r y p t k a b : M.Domain} (pc : KPair_d M p r y) (tc : KPair_d M t l p)
    (en : P.Node E k a b) (only : ∀ q, M.mem q E → q=t) : k=l ∧ a=r ∧ b=y := by
  obtain ⟨z,_,q,qe,c,c'⟩ := en
  obtain rfl := only q qe
  obtain ⟨rfl,rfl⟩ := J.injective c' tc
  exact ⟨rfl,J.injective c pc⟩

end GhNormTermData
#print axioms GhNormTermData.read_unique
end UltimateL.Intro.RankMarker
