import UltimateL_WoodinGHMoveCommon

/-! A positive answer in another assignment space transfers back to
the first evaluation table when the rank domain and the syntax agree.
The two carriers need not contain each other. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

variable {e c' m' x' α' β' X' E' a' s' t' p' z' : M.Domain}

include hw in
set_option maxHeartbeats 2000000 in
theorem gh_move_local (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (wb : M.mem w B) (xb : M.mem X B) (sb : M.mem s B)
    (zero : ∀ i, ¬ M.mem i e) (ex : M.mem e X)
    (left : GhStableSpace Z w X D) (right : GhStableSpace Z w X E)
    (original : GhFixedLocal Z B w X e a s x D)
    (other : GhFixedLocal Z C w X e a s y E)
    (inD : ∀ u, M.mem u B → M.IsSetFunctionFromTo J u w X → M.mem u D) :
    GhFixedLocal Z B w X e a s y D := by
  obtain ⟨c,R,n,f,g,m,F,k,G,L,_,_,_,_,_,_,_,_,_,_,sm,yx,nw,par,fill,up,prog,ev,kl,gl⟩ := other
  obtain ⟨c',V,_,_,_,m',F',k',H,T,cb,vb,_,_,_,mb,Fb,kb,hb,bt,sm',_,_,_,_,_,prog',tab,kt,_⟩ := original
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sm sm'
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 prog prog'
  have nb := tb w wb n nw
  have eb := tb X xb e ex
  have fb := gh_short_fill Z hw rb wb nb eb sb nw par fill
  have ff := fill.function_l J par ex
  have gb := gh_short_update Z rb xb fb eb (tb X xb y yx) ff up
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members o e fun i => iff_of_false (empty i) (zero i)
  have gd := (left f (inD f fb ff)).2 e (eq ▸ ow) y yx g up
  obtain ⟨op,ko⟩ := (prog.2.1.2.1.2.2 k).mp prog.2.2
  have ge := ((seval_row_l J Z prog.2.1 ev ko kl g).mp gl).1
  have law := gh_move_common Z left right prog.2.1 tab ev prog.2.2 gd ge
  exact ⟨c,R,n,f,g,m,F,k,H,T,cb,vb,nb,fb,gb,mb,Fb,kb,hb,bt,sm,yx,nw,par,fill,up,
    prog,tab,kt,(ssat_value_l J Z tab kt g).mp (law.mpr ⟨G,L,ev,kl,gl⟩)⟩

#print axioms gh_move_local
end UltimateL.Intro.RankMarker
