import UltimateL_WoodinSteelMovedFiniteCandidate
/-! Gluing compatible finite copied candidates along an ordinary
branch added by an arbitrary full extension. No new infinite seed is
pulled to the ground. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
private theorem graph_univalent {F : M.Domain}
    (uniq : ∀ a u v, Rd_entry_d a u F → Rd_entry_d a v F → u = v) :
    ∀ a u v, Rd_entry_d a u (e.map F) → Rd_entry_d a v (e.map F) → u = v := by
  intro a u v au av
  obtain ⟨a,u,au₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full au
  obtain ⟨a',v,av₀,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full av
  have same := e.inj eq
  subst a'
  exact congrArg e.map (uniq a u v au₀ av₀)

include Z W in
theorem steel_glue_new_seed_candidate {w H Q T P Q' T' U F i : M.Domain} {x f : N.Domain}
    (hw : M.IsOmega w) (inh : ∃ y, M.mem y P)
    (uq : ∀ a u v, Rd_entry_d a u F → Rd_entry_d a v F → u = v)
    (ui : ∀ a u v, Rd_entry_d a u i → Rd_entry_d a v i → u = v)
    (finite : ∀ l s a b, M.mem l w → Fn0_d l w s → Fn0_d l H a → Fn0_d l Q b → M.mem b T → Td_zip_d s a b →
      ∃ t, Fn0_d l U t ∧ TypedCandidate (M:=M) w P Q' T' s t ∧
        ∀ n v, Rd_entry_d n v t → SeedAt (M:=M) H F i a n v)
    (branch : Through (M:=N) (e.map w) (e.map H) (e.map Q) (e.map T) x f) :
    ∃ tower, Fn0_d (e.map w) (e.map U) tower ∧
      Rq_candidate_d (e.map w) (e.map P) (e.map Q') (e.map T') x tower ∧
      (∀ n v, Rd_entry_d n v tower → SeedAt (M:=N) (e.map H) (e.map F) (e.map i) f n v) := by
  let hZF := W
  let K := ZF.modelsKP Z
  let K' := ZF.modelsKP W
  have ω := image_omega_kp_l e.map e.inj e.full Z K' hw
  have ow := ω.isOrdinal K'
  obtain ⟨xx,ff,path⟩ := branch
  let xf := fn0_function_l K' xx
  let wf := fn0_function_l K' ff
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) W.1
  have stage l (lw : N.mem l (e.map w)) : ∃ t, Fn0_d l (e.map U) t ∧
      Rq_candidate_d (e.map w) (e.map P) (e.map Q') (e.map T') x t ∧
      ∀ n v, Rd_entry_d n v t → SeedAt (M:=N) (e.map H) (e.map F) (e.map i) f n v := by
    obtain ⟨s,a,b,fs,sx,fa,af,bt,fb,zz⟩ := path l lw
    obtain ⟨l,lw₀,rfl⟩ := (e.full w l).mp lw
    obtain ⟨l',s,_,fs₀,eq,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw ω lw (fn0_function_l K' fs)
    obtain rfl := e.inj eq
    obtain ⟨l',a,_,fa₀,eq,rfl⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw ω lw (fn0_function_l K' fa)
    obtain rfl := e.inj eq
    obtain ⟨b,bt₀,rfl⟩ := (e.full T b).mp bt
    have fb₀ := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mpr fb
    have zz₀ := (rq_zip_image_l Z W e.map e.inj e.full fs₀.1.1 fa₀.1.1 (fn0_function_l K fb₀).1.1).mpr zz
    obtain ⟨t,ft,good,rows⟩ := finite _ s a b lw₀ (fn0_of_function_l K fs₀) (fn0_of_function_l K fa₀) fb₀ bt₀ zz₀
    have ft' := (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp ft
    have ca := (steel_finite_typed_candidate_absolute Z W e hw inh lw₀ ft).mp good
    have sCut := (ds_restrict_iff_l J (fn0_function_l K' fs) xf.1).mpr sx
    refine ⟨e.map t,ft',(rq_candidate_cut_l W ft' (fun _ h => h) (ow.mem lw) xf.1 (fn0_function_l K' fs) sCut).mpr ca.1,?_⟩
    intro n v nv
    obtain ⟨n,v,nv₀,rfl,rfl⟩ := image_entry_pull_l K W.1 e.map e.inj e.full nv
    obtain ⟨a',u,fn,sub,au,uv⟩ := rows n v nv₀
    exact ⟨e.map a',e.map u,(rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp fn,
      fun p hp => af p (((image_subset_iff_l e.map e.inj e.full).mpr sub) p hp),
      (edge _ _ _).mp au,(edge _ _ _).mp uv⟩
  have unique {n u v} (hu : SeedAt (M:=N) (e.map H) (e.map F) (e.map i) f n u)
      (hv : SeedAt (M:=N) (e.map H) (e.map F) (e.map i) f n v) : u = v := by
    obtain ⟨s,t,fs,su,st,tu⟩ := hu
    obtain ⟨s',t',fs',su',st',tv⟩ := hv
    obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K' fs) wf.1).mpr su).eq W.1
      ((ds_restrict_iff_l J (fn0_function_l K' fs') wf.1).mpr su')
    obtain rfl := graph_univalent Z W e uq _ _ _ st st'
    exact graph_univalent Z W e ui _ _ _ tu tv
  let ω₁ := e.map w
  let U₁ := e.map U
  let H₁ := e.map H
  let F₁ := e.map F
  let i₁ := e.map i
  obtainₛ tower,fn,law := ⟪n ∈ ω₁ ↦ v ∈ U₁ | SeedAt(H₁,F₁,i₁,f,n,v) ∧ v ∈ U₁⟫ using J
  case total =>
    intro n nw
    obtain ⟨l,sl,lw⟩ := ω.1.2 n nw
    obtain ⟨t,ft,_,seed⟩ := stage l lw
    obtain ⟨v,vU,nv⟩ := ft.2.1 n sl.predecessor_mem
    exact ⟨v,seed n v nv,vU⟩
  have patch {l t} (lw : N.mem l (e.map w)) (ft : Fn0_d l (e.map U) t)
      (seed : ∀ n v, Rd_entry_d n v t → SeedAt (M:=N) (e.map H) (e.map F) (e.map i) f n v)
      {n v} (nl : N.mem n l) : Rd_entry_d n v tower ↔ Rd_entry_d n v t := by
    refine ⟨fun nv => ?_,fun nv => (law n v).mpr ⟨ow.transitive l lw n nl,seed n v nv,(ft.bound_l nv).2⟩⟩
    obtain ⟨v',_,nv'⟩ := ft.2.1 n nl
    exact unique (seed n v' nv') ((law n v).mp nv).2.1 ▸ nv'
  refine ⟨tower,fn0_of_function_l K' fn,⟨?_,?_⟩,fun n v nv => ((law n v).mp nv).2.1⟩
  · intro n u nu
    obtain ⟨l,sl,lw⟩ := ω.1.2 n (fn.input_mem_of_pairMember nu)
    obtain ⟨t,ft,ca,seed⟩ := stage l lw
    have read {v} := patch lw ft seed (v:=v) sl.predecessor_mem
    obtain ⟨E,v,X,s,nv,ev,words,fs,sx,sec⟩ := ca.1 n u (read.mp nu)
    exact ⟨E,v,X,s,read.mpr nv,ev,words,fs,sx,sec⟩
  · intro n m u v nu mv sub
    have nw := fn.input_mem_of_pairMember nu
    have mw := fn.input_mem_of_pairMember mv
    obtain ⟨l,sl,lw⟩ := ω.1.2 m mw
    have nl : N.mem n l := (sl n).mpr (by
      rcases ordinal_subset_cases_l K' (ow.mem nw) (ow.mem mw) sub with eq | lt
      · exact .inr (eq ▸ fun _ => Iff.rfl)
      · exact .inl lt)
    obtain ⟨t,ft,ca,seed⟩ := stage l lw
    exact ca.2 n m u v ((patch lw ft seed nl).mp nu) ((patch lw ft seed sl.predecessor_mem).mp mv) sub

#print axioms steel_glue_new_seed_candidate
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
