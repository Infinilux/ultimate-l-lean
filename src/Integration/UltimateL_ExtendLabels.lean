import UltimateL_CollapseLabels

/-! # Transport of open labels to a larger bounded stage -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C
variable {ω α β K P U J Q S B E b L : M.Domain}
    (low : Levy Z ω α K P U) (high : Levy Z ω β J Q S)
    (oa : M.IsOrdinal α) (ab : M.MemberSubset α β) (hw : M.IsOmega ω)
    (lab : Labels (M := M) B E P U b L)

include low high oa in
theorem common_front {p q t : M.Domain} (hp : M.mem p P) (hq : M.mem q P)
    (ht : M.mem t Q) (pt : M.MemberSubset p t) (qt : M.MemberSubset q t) :
    Cmp_d M P U P p q := by
  obtain ⟨A,R,tail⟩ := ordinary_tail_exists C K Q
  obtain ⟨r,s,hr,hs,h⟩ := ordinary_split C low high tail oa ht
  have front {x} (hx : M.mem x P) (xt : M.MemberSubset x t) : Entry_d M r x U :=
    (low.order _ _).mpr ⟨hr,hx,fun y hy =>
      (join_front tail hs h (old_front C low hx hy)).mp (xt y hy)⟩
  exact ⟨r,⟨hr,not_self hr Z,front hp pt⟩,front hq qt⟩

include low high oa ab hw lab in
theorem extend_labels (hb : M.mem b P) :
    ∃ H, Labels (M := M) B E Q S b H ∧
      ∀ r V, Entry_d M r V H → ∃ p, Entry_d M p V L ∧ M.MemberSubset p r := by
  have zf := Z
  obtain ⟨A,R,tail⟩ := ordinary_tail_exists C K Q
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct Z I Q B
  obtainₛ H,h := ⟪z ∈ Y | ∃ r V p, ∃ t ∈ A, kpair0_sat_l(z,r,V) ∧
    entry_sat_l(p,V,L) ∧ JoinGraphs(p,t,r)⟫
  have read (r V) : Entry_d M r V H ↔ M.mem r Q ∧
      ∃ p t, M.mem t A ∧ Entry_d M p V L ∧ JoinGraphs p t r := by
    constructor
    · rintro ⟨z,rz,hz⟩
      obtain ⟨zy,r',V',p,t,ht,rz',pv,j⟩ := (h z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M rz rz'
      obtain ⟨r',hr,_,_,eq⟩ := (prod z).mp zy
      exact ⟨(kpair_injective_l M eq rz).1 ▸ hr,p,t,ht,pv,j⟩
    · rintro ⟨hr,p,t,ht,pv,j⟩
      obtain ⟨z,rz⟩ := I.total r V
      exact ⟨z,rz,(h z).mpr ⟨(prod z).mpr ⟨r,hr,V,(lab.bounds _ _ pv).2.1,rz⟩,
        r,V,p,t,ht,rz,pv,j⟩⟩
  have project {r V} (rv : Entry_d M r V H) : ∃ p, Entry_d M p V L ∧ M.MemberSubset p r := by
    obtain ⟨_,p,t,_,pv,j⟩ := (read _ _).mp rv
    exact ⟨p,pv,fun x hx => (j x).mpr (.inl hx)⟩
  have combine {r V p t p'} (ht : M.mem t A) (j : JoinGraphs p t r)
      (pv : Entry_d M p' V L) (le : M.MemberSubset p p') :
      ∃ q, Entry_d M q V H ∧ M.MemberSubset r q := by
    obtain ⟨q,hq,join⟩ := ordinary_join C low high tail ab hw (lab.bounds _ _ pv).1 ht
    exact ⟨q,(read q V).mpr ⟨hq,p',t,ht,pv,join⟩,fun x hx =>
      (join x).mpr (((j x).mp hx).imp (le x) id)⟩
  refine ⟨H,⟨?_,?_,?_,?_,?_,?_,lab.order⟩,fun _ _ => project⟩
  · intro r V rv
    obtain ⟨p,pv,pr⟩ := project rv
    have h' := lab.bounds p V pv
    exact ⟨((read _ _).mp rv).1,h'.2.1,fun x hx => pr x (h'.2.2 x hx)⟩
  · intro r hr br
    obtain ⟨p,t,hp,ht,j⟩ := ordinary_split C low high tail oa hr
    have bp : M.MemberSubset b p := by
      intro x hx
      exact (join_front tail ht j (old_front C low hb hx)).mp (br x hx)
    obtain ⟨p',V,pv,le⟩ := lab.dense p hp bp
    obtain ⟨q,qv,rq⟩ := combine ht j pv le
    exact ⟨q,V,qv,rq⟩
  · intro r V rv W hh wv
    obtain ⟨_,p,t,ht,pv,j⟩ := (read _ _).mp rv
    obtain ⟨p',V',pv',le,sub⟩ := lab.move p V pv W hh wv
    obtain ⟨q,qv,rq⟩ := combine ht j pv' le
    exact ⟨q,V',qv,rq,sub⟩
  · intro r V rv q hq rq
    obtain ⟨p,pv,pr⟩ := project rv
    obtain ⟨u,t,hu,ht,j⟩ := ordinary_split C low high tail oa hq
    have pu : M.MemberSubset p u := fun x hx =>
      (join_front tail ht j (old_front C low (lab.bounds _ _ pv).1 hx)).mp (rq x (pr x hx))
    obtain ⟨p',V',pv',le,sub⟩ := lab.meet p V pv u hu pu
    obtain ⟨y,yv,qy⟩ := combine ht j pv' le
    exact ⟨y,V',yv,qy,sub⟩
  · rintro r V q W rv qw ⟨t,ht,tq⟩
    obtain ⟨p,pv,pr⟩ := project rv
    obtain ⟨u,uw,uq⟩ := project qw
    exact lab.compatible p V u W pv uw (common_front C low high oa
      (lab.bounds _ _ pv).1 (lab.bounds _ _ uw).1 ht.1
      (fun x hx => ((high.order _ _).mp ht.2.2).2.2 _ (pr x hx))
      (fun x hx => ((high.order _ _).mp tq).2.2 _ (uq x hx)))
  · intro W hh
    obtain ⟨p,V,pv,vw⟩ := lab.start W hh
    obtain ⟨t,empty,_⟩ := hw.1.1
    have ht := (tail.conditions t).mpr ⟨(high.conditions t).mpr
      ⟨ZF.fn_empty_l I Z hw empty,fun _ _ ⟨x,_,hx⟩ => (empty x hx).elim⟩,
      fun x hx => (empty x hx).elim⟩
    obtain ⟨r,hr,j⟩ := ordinary_join C low high tail ab hw (lab.bounds _ _ pv).1 ht
    exact ⟨r,V,(read _ _).mpr ⟨hr,p,t,ht,pv,j⟩,vw⟩

end UltimateL.Intro.WeakCollapse
