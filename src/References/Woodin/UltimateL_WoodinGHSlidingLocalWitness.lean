import UltimateL_WoodinGHSlidingRankAssign
import UltimateL_WoodinGHSlidingTruth
import UltimateL_WoodinGHReadyLocalTruth

/-! For one fixed ordinal program, the finite evaluator has a unique
syntax, memory relation, fill and evaluation table. All alternative
positive outputs therefore use the same fixed small enclosure; only
the final updated environment varies, and it belongs to a retained
truth row. This allows the unchanged decoder's local verification to
be treated by one bounded relativized formula. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

section Syntax
variable {N : Structure.{0}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation N)
  (hE : Extensional N)

set_predicate GhSmallFixedRead / ghSmallFixedRead_m (w X e a s x E) in N using I,hE :=
  ⟪∃ c R n f g m F k H Y, smem_sat_l(c,X,R) ∧ x ∈ X ∧ n ∈ w ∧ Fn0_d(n,X,s) ∧
    senv_fill_sat_l(w,e,n,s,f) ∧ senv_update_sat_l(f,e,x,g) ∧ sformula_sat_l(w,a,m,F,k) ∧
    seval_sat_l(X,R,E,F,m,H) ∧ rd_entry0_sat_l(k,Y,H) ∧ g ∈ Y⟫

end Syntax

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
set_option maxHeartbeats 1200000 in
theorem gh_fixed_local_enclosed {D U w X e a s x y E : M.Domain} (trD : M.TransitiveSet D)
    (pos : GhFixedLocal Z D w X e a s x E)
    (candidate : GhFixedLocal Z U w X e a s y E) :
    GhFixedLocal Z D w X e a s y E := by
  obtain ⟨c,R,n,f,g,m,F,k,H,Y,cd,rd,nd,fd,gd,md,Fd,kd,Hd,Yd,sm,xx,nw,sf,fill,update,prog,eval,kY,gY⟩ := pos
  obtain ⟨c',R',n',f',g',m',F',k',H',Y',_,_,_,_,_,_,_,_,_,_,sm',yx,nw',sf',fill',update',
    prog',eval',kY',gY'⟩ := candidate
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sm sm'
  have en := sf.2.1.eq Z.1 sf'.2.1
  subst n'
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 prog prog'
  have ef := senv_fill_unique_l J Z.1 fill fill'
  subst f'
  have eH := seval_unique_l J Z eval eval'
  subst H'
  have eY := (eval.1.2.1).2 k Y Y' kY kY'
  subst Y'
  exact ⟨c,R,n,f,g',m,F,k,H,Y,cd,rd,nd,fd,trD Y Yd g' gY',md,Fd,kd,Hd,Yd,sm,yx,nw,sf,
    fill,update',prog,eval,kY,gY'⟩

variable {D : M.Domain} (tr : M.TransitiveSet D)
    (ne : Nonempty {v // M.mem v D}) (rd : Rd_closed_d D)
local_alias "N" => rt_model_l D ne
local_alias "P" => gh_rud_pair Z rd
local_alias "I" => rt_pair_l tr ne Z.1 P

include Z tr rd in
set_option maxHeartbeats 1500000 in
theorem gh_small_fixed_read
    (w X e a s x E : N.Domain) :
    GhSmallFixedRead I w X e a s x E ↔
      GhFixedLocal Z D w.val X.val e.val a.val s.val x.val E.val := by
  let sm := rt_smem_l Z.1 (KP.exists_pair K) tr ne P
  let fill := gh_rud_fill Z tr ne rd
  let up := gh_rud_update Z tr ne rd
  let syn := rt_sformula_l K tr ne P
  let ev := gh_rud_seval Z tr ne rd
  let entry := rt_entry_l tr ne Z.1
  let fn := rt_fn_l tr ne Z.1
  constructor
  · rintro ⟨c,R,n,f,g,m,F,k,H,Y,cs,xx,nw,sf,hf,hg,sa,se,ky,gy⟩
    exact ⟨c.val,R.val,n.val,f.val,g.val,m.val,F.val,k.val,H.val,Y.val,
      c.property,R.property,n.property,f.property,g.property,m.property,F.property,k.property,H.property,Y.property,
      (sm c X R).mp cs,xx,nw,fn0_function_l K ((fn n X s).mp sf),(fill w e n s f).mp hf,(up f e x g).mp hg,
      (syn w a m F k).mp sa,(ev X R E F m H).mp se,(entry k Y H).mp ky,gy⟩
  rintro ⟨c,R,n,f,g,m,F,k,H,Y,cd,Rd,nd,fd,gd,md,Fd,kd,Hd,Yd,cs,xx,nw,fs,hf,hg,sa,se,ky,gy⟩
  let c' : N.Domain := ⟨c,cd⟩
  let R' : N.Domain := ⟨R,Rd⟩
  let n' : N.Domain := ⟨n,nd⟩
  let f' : N.Domain := ⟨f,fd⟩
  let g' : N.Domain := ⟨g,gd⟩
  let m' : N.Domain := ⟨m,md⟩
  let F' : N.Domain := ⟨F,Fd⟩
  let k' : N.Domain := ⟨k,kd⟩
  let H' : N.Domain := ⟨H,Hd⟩
  let Y' : N.Domain := ⟨Y,Yd⟩
  exact ⟨c',R',n',f',g',m',F',k',H',Y',(sm c' X R').mpr cs,xx,nw,(fn n' X s).mpr (fn0_of_function_l K fs),
    (fill w e n' s f').mpr hf,(up f' e x g').mpr hg,(syn w a m' F' k').mpr sa,
    (ev X R' E F' m' H').mpr se,(entry k' Y' H').mpr ky,gy⟩

noncomputable def ghSlidingFixedVerify : Formula 1 8 :=
  ghSlide_m (ghSmallFixedRead_m (𝒞 := kpair_convention_l)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6))
    (.bound 7) (fun i => .bound i.castSucc)

theorem gh_sliding_fixed_verify_closed : ghSlidingFixedVerify.FreeClosed :=
  gh_slide_closed _ (ghSmallFixedRead_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl)
    _ _ rfl (fun _ => rfl)

theorem gh_sliding_fixed_verify_delta : ghSlidingFixedVerify.IsDelta0 := gh_slide_delta ..

noncomputable def ghSlidingFixedQueries : Lr_family :=
  ghPureQueries ghSlidingFixedVerify gh_sliding_fixed_verify_closed

include Z tr rd in
theorem gh_sliding_fixed_read_iff (w X e a s x E : N.Domain) :
    Formula.satisfies (⟨fun i => [w.val,X.val,e.val,a.val,s.val,x.val,E.val,D].get i,
      fun _ => D⟩ : Env M 8) ghSlidingFixedVerify ↔
      GhFixedLocal Z D w.val X.val e.val a.val s.val x.val E.val := by
  let ρ : Env M 8 := ⟨fun i => [w.val,X.val,e.val,a.val,s.val,x.val,E.val,D].get i,fun _ => D⟩
  let η : Env N 7 := ⟨fun i => [w,X,e,a,s,x,E].get i,fun _ => e⟩
  have keys : ∀ i : Fin 7, (ρ.bound i.castSucc) = (η.bound i).val :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))
  exact (gh_slide_sat tr ne _ (ghSmallFixedRead_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl)
    η ρ (.bound 7) (fun i => .bound i.castSucc) rfl keys).trans
    ((ghSmallFixedRead_sat_l I (rt_model_ext_l Z.1 tr ne) η
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).trans
      (gh_small_fixed_read Z tr ne rd w X e a s x E))

#print axioms gh_fixed_local_enclosed
#print axioms gh_sliding_fixed_read_iff
end UltimateL.Intro.RankMarker
