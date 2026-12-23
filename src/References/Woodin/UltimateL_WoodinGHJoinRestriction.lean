import UltimateL_WoodinGHNumberedFlip

/-! In each finite section, replace the full tree on the witness
coordinate by a supported tree. The quotient digits agree on a
measure-one set, including at prefixes excluded by the guard. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q B e N κ I C F p l A a U H T J₀ D G V s L b : M.Domain}
    (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo J e Q B)
    (schedule : GhSchedule (M := M) ω N) (tab : Fn0_d I C F)
    (tree : Tree_d H T) (supp : GhFiniteSupport (M := M) ω P Q T F)
    (full : GhJoinTree Z ω P Q H J₀ B e D G U)
    (thin : GhJoinTree Z ω P Q T J₀ B e D G V)

include tree full thin in
theorem gh_join_subset : M.MemberSubset V U := by
  intro q qv
  obtain ⟨qg,h⟩ := (thin q).mp qv
  refine (full q).mpr ⟨qg,?_⟩
  intro r rq n nw x y xf yf rf z
  obtain ⟨t,v,tf,vf,xt,c,ct,k⟩ := h r rq n nw x y xf yf rf z
  exact ⟨t,v,tf,vf,xt,c,tree.1 c ct,k⟩

include inj tree full thin in
theorem gh_join_restrict {q u : M.Domain}
    (car : GhCarrier (M := M) ω B D U l s A)
    (res : GhCarrier (M := M) ω B D V l s L)
    (qt : M.mem q T) (code : Fseq_recode_d J e q u) (ua : M.mem u A) : M.mem u L := by
  obtain ⟨n,nl,uf,x,xf,xs,d,du,df,z⟩ := (car u).mp ua
  obtain ⟨dg,h⟩ := (full d).mp du
  refine (res u).mpr ⟨n,nl,uf,x,xf,xs,d,(thin d).mpr ⟨dg,?_⟩,df,z⟩
  intro r rd i iw y v yf vf rf yv
  obtain ⟨t,w,tf,wf,yt,c,ch,cf,tw,cv⟩ := h r rd i iw y v yf vf rf yv
  have vu := ((Td_zip_d.subset_l Z yf vf rf yv z).mp rd).2
  have cq := (Fseq_recode_d.subset_l J inj (fn0_function_l K cf) cv code).mpr vu
  exact ⟨t,w,tf,wf,yt,c,tree.2 q qt c ch cq,cf,tw,cv⟩

include inj schedule tab tree supp full thin in
set_option maxHeartbeats 800000 in
theorem gh_join_thin_word {r t : M.Domain} (wk : M.mem ω κ)
    (car : GhCarrier (M := M) ω B D U l s A)
    (res : GhCarrier (M := M) ω B D V l s L)
    (sub : M.MemberSubset L A) (fn : Fn0_d L κ b)
    (values : ∀ u, M.mem u L → ∀ d, Rd_entry_d u d a ↔ Rd_entry_d u d b)
    (left : GhBatchWord Z ω P Q e N κ F p l A a r)
    (right : GhBatchWord Z ω P Q e N κ F p l L b t) : r = t := by
  apply left.1.ext_l Z.1 right.1
  intro i hi
  obtain ⟨y,_,iy⟩ := left.1.2.1 i hi
  obtain ⟨z,_,iz⟩ := right.1.2.1 i hi
  obtain ⟨_,w,n,M₀,f,iw,wf,wm,pf,X,Y,δ,q,xs,spec,fy⟩ := (left.2 i y).mp iy
  obtain ⟨_,w',n',M₁,g,iw',wf',wm',pg,lab⟩ := (right.2 i z).mp iz
  obtain rfl := schedule.2.1 _ _ _ iw iw'
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K wf).2.1 (fn0_function_l K wf').2.1
  obtain rfl := (fn0_function_l K tab).1.2 _ _ _ wm wm'
  obtain ⟨j,jw,_,wj⟩ := schedule.2.2.1 _ _ iw
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K wf).2.1 (fn0_function_l K wj).2.1
  obtain ⟨E,em,hit⟩ := supp n w M₀ jw wf wm
  have chart := (rq_ordinal_spec_l Z).mp spec
  have eq : y = z := by
    refine (chart.read f g y z fy ((gh_label_read Z xs chart).mp lab)).1.mpr ⟨E,em,?_⟩
    intro v ve
    obtain ⟨vf,c,ct,cf,wv⟩ := hit v ve
    obtain ⟨u,_,cu⟩ := ZF.fseq_compose_l J Z inj.1 (fn0_function_l K cf)
    by_cases ul : M.mem u L
    · obtain ⟨d,dk,ud⟩ := fn.2.1 u ul
      exact ⟨d,dk,(pf v vf d).mpr ((gh_packed_value Z cf wv cu).mpr
        (.inl ⟨sub u ul,(values u ul d).mpr ud⟩)),
        (pg v vf d).mpr ((gh_packed_value Z cf wv cu).mpr (.inl ⟨ul,ud⟩))⟩
    · have ua := fun h => ul (gh_join_restrict Z inj tree full thin car res ct cu h)
      exact ⟨ω,wk,(pf v vf ω).mpr ((gh_packed_value Z cf wv cu).mpr (.inr ⟨ua,rfl⟩)),
        (pg v vf ω).mpr ((gh_packed_value Z cf wv cu).mpr (.inr ⟨ul,rfl⟩))⟩
  exact ⟨y,iy,eq.symm ▸ iz⟩

#print axioms gh_join_subset
#print axioms gh_join_restrict
#print axioms gh_join_thin_word
end UltimateL.Intro.RankMarker
