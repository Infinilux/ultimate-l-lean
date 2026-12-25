import UltimateL_WoodinGHBoundedLayerWidth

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
theorem gh_layer_short_body (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ i j L P H V F W, M.IsOrdinalAddition J i ζ w ∧ M.IsOrdinalAddition J j i w ∧
       M.mem w U ∧ M.mem R U ∧ M.mem x U ∧ M.mem q U ∧
      M.mem j U ∧ M.mem L U ∧ M.mem P U ∧ M.mem ζ U ∧ M.mem H U ∧ M.mem S U ∧
      M.mem V U ∧ M.mem F U ∧ M.mem W U ∧
      GhLayerCore (M:=M) w R x q j L P ζ H S V F W ∧ GhLayerLowDecode Z L w q x := by
  obtain ⟨P,H,pu,hu,all⟩ := gh_layer_index_tail Z real idx xr hard frame sw st
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have copy := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩,zb,_⟩ := copy
  have wb := lev.1.transitive ζ zb w wz
  obtain ⟨i,one,zi,ib,li⟩ := gh_spill_plus_omega Z real.1 seed.transitive lev su ready wb zb
  obtain ⟨j,two,ij,jb,lj⟩ := gh_spill_plus_omega Z real.1 seed.transitive lev su ready wb ib
  obtain ⟨L,jl⟩ := ja_value_exists_l S P₀ j
  have up : Ja_d S j L := ⟨lj.1,jl⟩
  have zj := lj.1.transitive i ij ζ zi
  obtain ⟨qz,_,_,fr,⟨ql,xl,_⟩,_⟩ := gh_sliding_spill_gap Z real idx dc ad xr hard
    frame sw st zi ij jb li lj up

  have ju := ja_ordinal_subset_l P₀ seed.transitive lev.1 lev.2 j jb
  have lu := ja_mem_l S P₀ jb jl lev.2
  have tr := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨W,V,F,wu,vu,fu,cert,jv,entry⟩ :=
    gh_local_native_jensen_certificate Z tu su ready ju lj.1 up
  have zu := ja_ordinal_subset_l P₀ tr lev.1 lev.2 ζ zb
  exact ⟨i,j,L,P,H,V,F,W,one,two,tu ζ zu w wz,tu S su R rs,tu L lu x xl,tu ζ zu q qz,ju,lu,pu,zu,hu,su,vu,fu,wu,
    ⟨lj.1.transitive ζ zj w wz,qz,ql,xl,ja_seed_l S P₀ up.2 R rs,tr,lj.1,lj.2.2,cert,jv,entry,all j L zj jb lj up⟩,
    τ,α,X,D,sw,st,fr⟩

include Z real idx dc ad xr hard in
set_option maxHeartbeats 3800000 in
/-- Strict compression of both the genuine level and the *complete*
real-part order type. S, R and x are fixed. The ordinal argument of
the original decoder is allowed to move. No presentation is asserted. -/
theorem gh_layer_narrow_compression (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ j L P η H q', M.mem j ζ ∧ M.mem η ζ ∧ M.mem q' η ∧
      M.mem w j ∧ M.IsLimitOrdinal j ∧ Ja_d S j L ∧ M.mem R L ∧
      GhLayerIndex (M:=M) w R L P η H ∧ GhLayerLowDecode Z L w q' x ∧ ∀ δ, M.mem w δ → M.IsLimitCardinal J δ → M.mem η δ → M.mem j δ := by
  obtain ⟨i,j,L,P,H,V,F,W,one,two,wu,ru,xu,qu,ju,lu,pu,zu,hu,su,vu,fu,wu',core,low⟩ :=
    gh_layer_short_body Z real idx dc ad xr hard frame sw st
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
  obtain ⟨B,T,C,_,tt,iso,fixed,small,sh,params,transfer⟩ := gh_sliding_hard_local_reflection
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

  have oz := hard.1.2.2.2.2.2.1.1.mem hard.2.1
  exact fun _ wd lim ed => gh_layer_collapse_two_blocks Z real.1 tt iso oz
    (gh_layer_index_sound Z real index).2.1 li.1 ze jj one two wd lim ed

#print axioms gh_layer_short_body
#print axioms gh_layer_narrow_compression
end UltimateL.Intro.RankMarker
