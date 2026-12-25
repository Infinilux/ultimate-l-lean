import UltimateL_WoodinGHBoundedLayerBody

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)

include Z real idx dc ad xr hard in
set_option maxHeartbeats 1900000 in
theorem gh_layer_body_actual (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ j L P H V F W, M.mem w U ∧ M.mem R U ∧ M.mem x U ∧ M.mem q U ∧
      M.mem j U ∧ M.mem L U ∧ M.mem P U ∧ M.mem ζ U ∧ M.mem H U ∧ M.mem S U ∧
      M.mem V U ∧ M.mem F U ∧ M.mem W U ∧
      GhLayerCore (M:=M) w R x q j L P ζ H S V F W ∧ GhLayerLowDecode Z L w q x := by
  obtain ⟨j,L,P,H,zj,_,li,jl,ju,lu,pu,hu,qz,fr,⟨ql,xl,_⟩,index⟩ :=
    gh_layer_index_actual Z real idx dc ad xr hard frame sw st
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  obtain ⟨⟨_,_,_,_,seed,up,⟨su,ready⟩,_⟩,zb,_⟩ := hard
  have tr := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tu := ja_transitive_l S P₀ tr up.2
  obtain ⟨W,V,F,wu,vu,fu,cert,jv,entry⟩ :=
    gh_local_native_jensen_certificate Z tu su ready ju li.1 jl
  have zu := ja_ordinal_subset_l P₀ tr up.1 up.2 ζ zb
  exact ⟨j,L,P,H,V,F,W,tu ζ zu w wz,tu S su R rs,tu L lu x xl,tu ζ zu q qz,ju,lu,pu,zu,hu,su,vu,fu,wu,
    ⟨li.1.transitive ζ zj w wz,qz,ql,xl,ja_seed_l S P₀ jl.2 R rs,tr,li.1,li.2.2,cert,jv,entry,index⟩,
    τ,α,X,D,sw,st,fr⟩

noncomputable def ghLayerBoundedVerify : Formula 1 13 :=
  ghLayerBody_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)

theorem gh_layer_bounded_closed : ghLayerBoundedVerify.FreeClosed :=
  gh_layer_body_closed _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem gh_layer_bounded_delta : ghLayerBoundedVerify.IsDelta0 := gh_layer_body_delta ..

include Z in
theorem gh_layer_bounded_read (hw : M.IsOmega w) (R x q j L P η H S V F W : M.Domain) :
    Formula.satisfies (ℳ:=M) ⟨fun k => [w,R,x,q,j,L,P,η,H,S,V,F,W].get k,fun _ => S⟩
       ghLayerBoundedVerify ↔
      GhLayerCore (M:=M) w R x q j L P η H S V F W ∧ GhLayerLowDecode Z L w q x :=
  gh_layer_body_read Z (n:=13) ⟨fun k => [w,R,x,q,j,L,P,η,H,S,V,F,W].get k,fun _ => S⟩
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) hw

include Z real idx dc ad xr hard in
set_option maxHeartbeats 3800000 in
/-- Strict compression of both the genuine level and the *complete*
real-part order type. S, R and x are fixed. The ordinal argument of
the original decoder is allowed to move. No presentation is asserted. -/
theorem gh_layer_strict_compression (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ j L P η H q', M.mem j ζ ∧ M.mem η ζ ∧ M.mem q' η ∧
      M.mem w j ∧ M.IsLimitOrdinal j ∧ Ja_d S j L ∧ M.mem R L ∧
      GhLayerIndex (M:=M) w R L P η H ∧ GhLayerLowDecode Z L w q' x ∧ GhFixedHit (M:=M) L q' x := by
  obtain ⟨j,L,P,H,V,F,W,wu,ru,xu,qu,ju,lu,pu,zu,hu,su,vu,fu,wu',core,low⟩ :=
    gh_layer_body_actual Z real idx dc ad xr hard frame sw st
  have seed := hard.1.2.2.2.2.1
  have tr := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have xs := tr R rs x xr
  have ws : M.MemberSubset w S := by
    intro n nw
    obtain ⟨a,_,r,hr,hrx⟩ := ((real.2 x).mp xr).2.2 n nw
    obtain ⟨u,ur,nu⟩ := (kpair_union_l M hr n).mpr (.inl rfl)
    exact tr u (tr r (tr x xs r hrx) u ur) n nu
  obtain ⟨B,T,C,_,_,iso,fixed,small,sh,params,transfer⟩ := gh_sliding_hard_local_reflection
    Z real idx xr hard ghLayerBoundedVerify gh_layer_bounded_closed gh_layer_bounded_delta
      [w,R,x,q,j,L,P,ζ,H,S,V,F,W] (by simp [wu,ru,xu,qu,ju,lu,pu,zu,hu,su,vu,fu,wu'])
  have ss := fixed S sh (fun _ => id)
  have ww := fixed w (params w (by simp)) ws
  have rr := fixed R (params R (by simp)) (tr R rs)
  have xx := fixed x (params x (by simp)) (tr x xs)
  have fn := (iso.bijection_l K).1.1
  obtain ⟨q',_,qq⟩ := fn.2.2 q (params q (by simp))
  obtain ⟨j',jt,jj⟩ := fn.2.2 j (params j (by simp))
  obtain ⟨L',_,ll⟩ := fn.2.2 L (params L (by simp))
  obtain ⟨P',_,pp⟩ := fn.2.2 P (params P (by simp))
  obtain ⟨η,et,ze⟩ := fn.2.2 ζ (params ζ (by simp))
  obtain ⟨H',_,hh⟩ := fn.2.2 H (params H (by simp))
  obtain ⟨V',_,vv⟩ := fn.2.2 V (params V (by simp))
  obtain ⟨F',_,ff⟩ := fn.2.2 F (params F (by simp))
  obtain ⟨W',_,mm⟩ := fn.2.2 W (params W (by simp))
  have link : ∀ i : Fin 13, Rd_entry_d ([w,R,x,q,j,L,P,ζ,H,S,V,F,W].get i)
      ([w,R,x,q',j',L',P',η,H',S,V',F',W'].get i) C :=
    Fin.cases ww (Fin.cases rr (Fin.cases xx (Fin.cases qq (Fin.cases jj (Fin.cases ll (Fin.cases pp (Fin.cases ze (Fin.cases hh (Fin.cases ss (Fin.cases vv (Fin.cases ff (Fin.cases mm (fun i => i.elim0)))))))))))))
  have yes := (gh_layer_bounded_read Z real.1 R x q j L P ζ H S V F W).mpr ⟨core,low⟩
  obtain ⟨core',low'⟩ := (gh_layer_bounded_read Z real.1 R x q' j' L' P' η H' S V' F' W').mp
    ((transfer _ _ link).mp yes)
  obtain ⟨wj,qe,_,_,rl,_,li,jl,index⟩ := gh_layer_core_extract Z core'
  refine ⟨j',L',P',η,H',q',small j' jt li.1,small η et (gh_layer_index_sound Z real index).2.1,
    qe,wj,li,jl,rl,index,low',?_⟩
  obtain ⟨_,a',X',D',_,_,fr⟩ := low'
  exact (gh_cut_frames Z (ja_transitive_l S P₀ tr jl.2) (plain_jensen_limit_rud Z li jl)
    real.1 (ja_ordinal_subset_l P₀ tr li.1 jl.2 w wj)).mpr ⟨a',X',D',fr⟩

#print axioms gh_layer_body_actual
#print axioms gh_layer_bounded_read
#print axioms gh_layer_strict_compression
end UltimateL.Intro.RankMarker
