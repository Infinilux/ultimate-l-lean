import UltimateL_WoodinGHProgramPath

/-! Extending a coded accepting path by one step gives the required program fixed point. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)

include real np zero zw in
set_option maxHeartbeats 1400000 in
theorem gh_run_step (pr : M.mem p R) (qr : M.mem q R) (pq : Rd_entry_d p q E)
    (hit : GhFiniteRun Z w R N D E z q y) : GhFiniteRun Z w R N D E z p y := by
  obtain ⟨s,sr,n,nw,top,⟨v,vr,start,vy⟩,edges⟩ := hit
  obtain ⟨m,suc,mw⟩ := real.1.1.2 n nw
  obtain ⟨t,tr,add,keep⟩ := gh_set_row Z real np sr mw pr
  have zm : z ≠ m := fun e => zero n (e.symm ▸ suc.predecessor_mem)
  have nm : n ≠ m := fun e => KP.mem_irrefl_d K m (e ▸ suc.predecessor_mem)
  refine ⟨t,tr,m,mw,add,⟨v,vr,keep z zw zm v vr start,vy⟩,?_⟩
  intro i im
  rcases (suc i).mp im with ix|eq
  · have iw := (real.1.isOrdinal K).transitive m mw i im
    have ne : i ≠ m := fun e => KP.mem_irrefl_d K m (e ▸ im)
    obtain ⟨j,jw,step,u,ur,b,br,uj,bi,ub⟩ := edges i ix
    have jm : j ≠ m := by
      intro eq
      subst j
      obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((real.1.isOrdinal K).mem nw) suc step
      exact KP.mem_irrefl_d K n ix
    exact ⟨j,jw,step,u,ur,b,br,keep j jw jm u ur uj,keep i iw ne b br bi,ub⟩
  · obtain rfl := Z.1.eq_of_same_members i n eq
    exact ⟨m,mw,suc,p,pr,q,qr,add,keep _ nw nm q qr top,pq⟩

include real np zero zw in
theorem gh_finite_rows (D E : M.Domain) :
    ∃ U, GhProgramRows (M := M) R D E U ∧ ∀ p y, M.mem p R → M.mem y R →
      (Rd_entry_d p y U ↔ GhFiniteRun Z w R N D E z p y) := by
  obtainₛ U,_rel,h := ⟪p,y ∈ R | GhFiniteRun(w,R,N,D,E,z,p,y)⟫ using J
  have read p y (pr : M.mem p R) (yr : M.mem y R) :=
    (h p y).trans ((and_iff_right pr).trans (and_iff_right yr))
  refine ⟨U,?_,read⟩
  intro p y pr yr
  refine (read p y pr yr).trans ⟨fun run => ?_,?_⟩
  · rcases gh_run_cases Z real zero pr run with out|⟨q,qr,pq,k⟩
    · exact .inl out
    exact .inr ⟨q,qr,pq,(read q y qr yr).mpr k⟩
  · rintro (py|⟨q,qr,pq,qy⟩)
    · obtain ⟨s,sr,hit,_⟩ := gh_set_row Z real np pr zw pr
      exact ⟨s,sr,z,zw,hit,⟨p,pr,hit,py⟩,fun i iz => (zero i iz).elim⟩
    exact gh_run_step Z real np zero zw pr qr pq ((read q y qr yr).mp qy)

#print axioms gh_run_step
#print axioms gh_finite_rows
end UltimateL.Intro.RankMarker
