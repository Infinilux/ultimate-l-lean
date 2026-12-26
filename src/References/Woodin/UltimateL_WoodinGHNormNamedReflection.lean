import UltimateL_WoodinGHNormFiniteHull
import UltimateL_WoodinGHNormFiniteReflection
import UltimateL_WoodinGHLocalSeedBase
import UltimateL_WoodinGHLocalChartExtend

/-! A single real-named transitive structure carries the true relative
Jensen recursion certificate and the exact fixed formula on its
indicated Jensen stage. The height and ordinal parameter may change
under collapse. The seed, every real, and the asserted payoff do not. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

noncomputable def ghNormHullFrame_m : Formula 1 7 :=
  .conj (KP.ord0_m (.bound 1)) (.conj (KP.ord0_m (.bound 6))
    (.conj (ja_cert_m (.bound 0) (.bound 3) (.bound 4) (.bound 5))
      (.conj (.mem (.bound 1) (.bound 3)) (rd_entry0_m (.bound 1) (.bound 2) (.bound 4)))))

theorem gh_norm_hull_frame_closed : ghNormHullFrame_m.FreeClosed := by
  exact ⟨KP.ord0_m_freeClosed _ rfl,KP.ord0_m_freeClosed _ rfl,
    ja_cert_m_freeClosed _ _ _ _ rfl rfl rfl rfl,⟨rfl,rfl⟩,
    rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩

theorem gh_norm_hull_frame_delta : ghNormHullFrame_m.IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (KP.ord0_delta_l _) (.conj (ja_cert_delta_l ..)
    (.conj (.mem _ _) (rd_entry0_delta_l ..))))

include Z in
theorem gh_norm_hull_frame_read (ρ : Env M 7) :
    Formula.satisfies ρ ghNormHullFrame_m ↔
      M.IsOrdinal (ρ.bound 1) ∧ M.IsOrdinal (ρ.bound 6) ∧
      Rc_cert_d ja_op_s (ja_env_l (ρ.bound 0)) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) ∧
      M.mem (ρ.bound 1) (ρ.bound 3) ∧ Rd_entry_d (ρ.bound 1) (ρ.bound 2) (ρ.bound 4) := by
  simp only [ghNormHullFrame_m,Formula.satisfies_conj_iff,KP.ord0_sat_l K,
    ja_cert_sat_l Z.1,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
  rfl

private theorem norm_st_params_delta {n d} (q : Term d) (v : Fin n → Term d) :
    (st_params_m q v).IsDelta0 := by
  induction n with
  | zero => exact .truth
  | succ n ih => exact .conj (.mem _ _) (ih (fun i => v i.succ))

private theorem norm_st_delta {n d} (χ : Formula 1 n) (q : Term d) (v : Fin n → Term d) :
    (st_m χ q v).IsDelta0 :=
  .conj (.existsMem _ .truth) (.conj (norm_st_params_delta q v) (st_rel_delta_l ..))

include Z in
set_option maxHeartbeats 3100000 in
theorem gh_norm_real_named_reflection {w R f g S FS E r t : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (gen : ∀ x, La_d S x) (trS : M.TransitiveSet S) (rs : M.mem R S)
    (fs : M.IsSetFunctionFromTo J FS R S) (onto : M.IsSetSurjectiveOnto J FS R S)
    (rr : M.mem r R) (ot : M.IsOrdinal t) (χ : Formula 1 3) (cl : χ.FreeClosed)
    (pay : ∀ z, M.mem z R →
      (M.mem z E ↔ Formula.satisfies ⟨fun i => [z,r,t].get i,fun _ => S⟩ χ)) :
    ∃ T N β D F W A b, M.TransitiveSet T ∧ M.mem S T ∧ M.MemberSubset S T ∧
      M.IsSetFunctionFromTo J N R T ∧ M.IsSetSurjectiveOnto J N R T ∧
      M.mem β T ∧ M.mem D T ∧ M.mem F T ∧ M.mem W T ∧ M.mem A T ∧ M.mem b T ∧ M.mem b D ∧
      M.IsOrdinal β ∧ M.IsOrdinal b ∧
      Rc_cert_d ja_op_s (ja_env_l S) A F W ∧ M.mem β A ∧ Rd_entry_d β D F ∧
      Ja_d S β D ∧ (∀ z, M.mem z R → (M.mem z E ↔ St_d D χ (fun i => [z,r,b].get i))) := by
  obtain ⟨α,C,lev,keeps,reflect⟩ := gh_norm_reflect_actual_jensen Z real.1 gen χ cl [R,t]
  have rc := keeps R (by simp)
  have tc := ja_transitive_l S P₀ trS lev.2
  have ttC := keeps t (by simp)
  have point z (zr : M.mem z R) : M.mem z E ↔ St_d C χ (fun i => [z,r,t].get i) :=
    (pay z zr).trans (reflect ⟨fun i => [z,r,t].get i,fun _ => S⟩
      (Fin.cases (tc R rc z zr) (Fin.cases (tc R rc r rr) (Fin.cases ttC (fun i => i.elim0)))))
  obtain ⟨W₀,A₀,F₀,cert,aa,ac⟩ := (rc_value_sat_l Z.1 ja_op_s (ja_env_l S) α C).mp lev.2
  obtain ⟨γ,U,lim,up,kept⟩ := gh_norm_enclosing_limit Z real.1 [S,α,C,A₀,F₀,W₀,t] gen
  have sc := kept S (by simp)
  have tu := ja_transitive_l S P₀ trS up.2
  obtain ⟨δ,X,limX,upX,keepX⟩ := gh_norm_enclosing_limit Z real.1 [R,U,FS] gen
  have xu := keepX U (by simp)
  have rx := keepX R (by simp)
  obtain ⟨B0,bx,bf,ball,bs⟩ := gh_local_seed_base_from_chart Z real idx limX trS upX rx xu
    sc (tu S sc) (keepX FS (by simp)) fs onto
  let objects := [α,C,A₀,F₀,W₀,t]
  obtain ⟨Init,_,initF,ret,initAll⟩ := gh_local_chart_extend Z real idx limX trS upX rx xu bx bf
    objects (fun y hy => kept y (List.mem_cons_of_mem _ hy))
  have initS : ∃ u, M.mem u R ∧ Rd_entry_d u S Init := by
    obtain ⟨u,_,us⟩ := bs
    exact ret u S us
  let ϕ := ghNormHullFrame_m
  let ψ : Formula 1 4 := st_m χ (.bound 3) (fun i => .bound i.castSucc)
  have ψc : ψ.FreeClosed := st_closed_l χ cl _ _ rfl (fun _ => rfl)
  have ψd : ψ.IsDelta0 := norm_st_delta χ .. 
  let Φ := ⟨2,ghDiffQuery⟩ :: (ghPureQueries ϕ gh_norm_hull_frame_closed ++ ghPureQueries ψ ψc)
  obtain ⟨H,V,sub,sH,vf,vo,anchor,closed⟩ :=
    gh_norm_real_named_finite_hull Z real idx gen trS lim up sc fs onto initF initS Φ
  have name y (hy : y ∈ objects) : M.mem y H := by
    obtain ⟨u,ur,uy⟩ := initAll y hy
    exact anchor u y ur uy
  have all : M.MemberSubset S H := by
    intro y ys
    obtain ⟨u,_,uy⟩ := ball y ys
    obtain ⟨v,vr,vy⟩ := ret u y uy
    exact anchor v y vr vy
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let un : Nonempty {y // M.mem y U} := ⟨⟨S,sc⟩⟩
  have ext := gh_local_fragment_extensional Z sub hn un tu (fun q hq => by
    obtain rfl := List.mem_singleton.mp hq
    exact closed _ (List.mem_cons_self ..))
  obtain ⟨T,L,trans,iso,reads⟩ := mc_collapse_l P₀ ext
  have fn := iso.bijection_l K |>.1.1
  have keep y (ys : M.mem y S) : Rd_entry_d y y L := by
    obtain ⟨z,_,yz⟩ := fn.2.2 y (all y ys)
    exact (mc_fixed_transitive_l P₀ trS all ys ((reads y z).mp yz).2).symm ▸ yz
  obtain ⟨S',st,sedge⟩ := fn.2.2 S sH
  have eq := mc_fixed_subset_l P₀ trS all (show M.MemberSubset S S from fun _ => id)
    ((reads S S').mp sedge).2
  subst S'
  let tn : Nonempty {y // M.mem y T} := ⟨⟨S,st⟩⟩
  have image : M.MemberSubset S T := fun y ys => fn.output_mem_of_pairMember (keep y ys)
  have existsImage y (hy : y ∈ objects) := fn.2.2 y (name y hy)
  obtain ⟨β,bt,ab⟩ := existsImage α (by simp [objects])
  obtain ⟨D,dt,cd⟩ := existsImage C (by simp [objects])
  obtain ⟨A,at',ad⟩ := existsImage A₀ (by simp [objects])
  obtain ⟨F,ft,ff⟩ := existsImage F₀ (by simp [objects])
  obtain ⟨W,wt,ww⟩ := existsImage W₀ (by simp [objects])
  obtain ⟨b,tt,te⟩ := existsImage t (by simp [objects])
  have transfer {n : Nat} (φ : Formula 1 n) (cl₀ : φ.FreeClosed) (delta : φ.IsDelta0)
      (query : GhHullQueries sub hn un (ghPureQueries φ cl₀))
      (a : Fin n → M.Domain) (b : Fin n → M.Domain)
      (ah : ∀ i, M.mem (a i) H) (bt : ∀ i, M.mem (b i) T)
      (link : ∀ i, Rd_entry_d (a i) (b i) L) :
      Formula.satisfies ⟨a,fun _ => S⟩ φ ↔ Formula.satisfies ⟨b,fun _ => S⟩ φ := by
    let ρ : Env (rt_model_l H hn) n := ⟨fun i => ⟨a i,ah i⟩,fun _ => ⟨S,sH⟩⟩
    let η : Env (rt_model_l T tn) n := ⟨fun i => ⟨b i,bt i⟩,fun _ => ⟨S,st⟩⟩
    exact (rt_model_delta_l tu un delta (image_env_l (ghHullInc sub hn un) ρ)).symm.trans
      ((gh_local_fragment_agreement sub hn un φ cl₀ query ρ).symm.trans
        ((iso.toMc_map_d.formula_l hn tn φ cl₀ ρ η link).trans (rt_model_delta_l trans tn delta η)))
  let a := fun i : Fin 7 => [S,α,C,A₀,F₀,W₀,t].get i
  let y := fun i : Fin 7 => [S,β,D,A,F,W,b].get i
  have aq : ∀ i, M.mem (a i) H := Fin.cases sH
    (Fin.cases (name α (by simp [objects])) (Fin.cases (name C (by simp [objects]))
      (Fin.cases (name A₀ (by simp [objects])) (Fin.cases (name F₀ (by simp [objects]))
        (Fin.cases (name W₀ (by simp [objects])) (Fin.cases (name t (by simp [objects])) (fun i => i.elim0)))))))
  have yt : ∀ i, M.mem (y i) T := Fin.cases st (Fin.cases bt (Fin.cases dt
    (Fin.cases at' (Fin.cases ft (Fin.cases wt (Fin.cases tt (fun i => i.elim0)))))))
  have ey : ∀ i, Rd_entry_d (a i) (y i) L := Fin.cases sedge (Fin.cases ab (Fin.cases cd
    (Fin.cases ad (Fin.cases ff (Fin.cases ww (Fin.cases te (fun i => i.elim0)))))))
  have qc : GhHullQueries sub hn un (ghPureQueries ϕ gh_norm_hull_frame_closed) :=
    fun q hq => closed q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
  obtain ⟨ob,ot',cert',ba,bf'⟩ := (gh_norm_hull_frame_read Z ⟨y,fun _ => S⟩).mp
    ((transfer ϕ gh_norm_hull_frame_closed gh_norm_hull_frame_delta qc a y aq yt ey).mp
      ((gh_norm_hull_frame_read Z ⟨a,fun _ => S⟩).mpr ⟨lev.1,ot,cert,aa,ac⟩))
  have ld : Ja_d S β D := ⟨ob,(rc_value_sat_l Z.1 ja_op_s (ja_env_l S) β D).mpr (cert'.value_l bf')⟩
  obtain ⟨N,nf,compose⟩ := ZF.exists_compositionFunction Z J vf fn
  have no : M.IsSetSurjectiveOnto J N R T := by
    intro z zt
    obtain ⟨y,yh,yz⟩ := (iso.bijection_l K).2 z zt
    obtain ⟨u,ur,uy⟩ := vo y yh
    exact ⟨u,ur,(compose u z).mpr ⟨ur,y,uy,yz⟩⟩
  have bD : M.mem b D := (iso.member t C b D te cd).mp ttC
  refine ⟨T,N,β,D,F,W,A,b,trans,st,image,nf,no,bt,dt,ft,wt,at',tt,bD,ob,ot',cert',ba,bf',ld,?_⟩
  intro z zr
  have zs := trS R rs z zr
  have rs' := trS R rs r rr
  let a := fun i : Fin 4 => [z,r,t,C].get i
  let y := fun i : Fin 4 => [z,r,b,D].get i
  have aq : ∀ i, M.mem (a i) H := Fin.cases (all z zs) (Fin.cases (all r rs')
    (Fin.cases (name t (by simp [objects])) (Fin.cases (name C (by simp [objects])) (fun i => i.elim0))))
  have yt : ∀ i, M.mem (y i) T := Fin.cases (image z zs) (Fin.cases (image r rs')
    (Fin.cases tt (Fin.cases dt (fun i => i.elim0))))
  have ey : ∀ i, Rd_entry_d (a i) (y i) L := Fin.cases (keep z zs) (Fin.cases (keep r rs')
    (Fin.cases te (Fin.cases cd (fun i => i.elim0))))
  have qψ : GhHullQueries sub hn un (ghPureQueries ψ ψc) :=
    fun q hq => closed q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
  have argu (z r s v : M.Domain) :
      (fun i : Fin 3 => [z,r,s,v].get i.castSucc) = (fun i => [z,r,s].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have left : Formula.satisfies ⟨a,fun _ => S⟩ ψ ↔ St_d C χ (fun i => [z,r,t].get i) := by
    have h := st_sat_l χ cl (⟨a,fun _ => S⟩ : Env M 4) (.bound 3) (fun i => .bound i.castSucc)
    change Formula.satisfies ⟨a,fun _ => S⟩ ψ ↔ St_d C χ (fun i => [z,r,t,C].get i.castSucc) at h
    rwa [argu z r t C] at h
  have right : Formula.satisfies ⟨y,fun _ => S⟩ ψ ↔ St_d D χ (fun i => [z,r,b].get i) := by
    have h := st_sat_l χ cl (⟨y,fun _ => S⟩ : Env M 4) (.bound 3) (fun i => .bound i.castSucc)
    change Formula.satisfies ⟨y,fun _ => S⟩ ψ ↔ St_d D χ (fun i => [z,r,b,D].get i.castSucc) at h
    rwa [argu z r b D] at h
  exact (point z zr).trans (left.symm.trans ((transfer ψ ψc ψd qψ a y aq yt ey).trans right))

#print axioms gh_norm_real_named_reflection
end UltimateL.Intro.RankMarker
