import UltimateL_WoodinIssue30PullFailure
/-!
# Tower correctness from the same full signed window

For every successor Woodin below the common limit, a failure of
either sign would give a marked failure in one comparison ground.
The filter is chosen through the very strengthening witnessing the
failure, not through a new condition obtained by existential reflection.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

open Symmetric Window
variable (C) (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
  (wl : M.mem w Λ) (cof : Unbounded C Λ)
  (ψ : Rt_form_m 4) (high : Levy Z w Λ A P R)
  (l : List Request) (a : Packet M)
  (works : ∀ D : Diagram, Admits D l → Input ψ D → FiniteShell.Output ψ D)
  (start : Signal C w Λ P R ψ l a)
  (sd : StageWoodin k δ) (dl : M.mem δ Λ)

include dl in
theorem condition_at_limit {Y D ν : M.Domain}
    (rp : Issue30Rep C w δ Y Q T D ν) (hit : M.mem b Q) (rank : V_d I Λ V) :
    Ct_cond_d I w V b := by
  obtain ⟨W,_,_,_,r,c,_⟩ := rp
  obtain ⟨⟨bw,s⟩,h⟩ := (c b).mp hit
  exact ⟨⟨v_transitive_l I rank W (ZF.v_mem_l I Z r rank dl) b bw,s⟩,h⟩

include hw lim wl cof high works start sd dl in
set_option maxHeartbeats 3400000 in
theorem no_fault (φ : UnarySchema 5)
    (sign : φ = issue30VirtualReadSchema ψ ∨ φ = issue30Neg (issue30VirtualReadSchema ψ)) :
    Issue30NoFault C φ (args5 a) w δ := by
  rintro ⟨Y,Q₀,T₀,D,ν,ex,rp,b,bad⟩
  have mark : MarkedFault φ (args5 a) Q₀ T₀ D ν b := bad
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z lim.1
  have cond := condition_at_limit C dl rp mark.choose_spec.1 rank
  obtain ⟨p,read⟩ := pack_list C
    [A,P,R,a.tree,a.p,a.x,a.f,a.g,a.β,a.y,δ,Y,Q₀,T₀,D,ν]
  obtain ⟨F,c,t,L,eqc,s⟩ := selected_ground C hw lim wl rank cond cof ψ p
  have inside := read F.cw F.cn F.diag F.ground ⟨F.x,F.packed⟩
  obtain ⟨A',oa⟩ := inside A (by simp)
  obtain ⟨P',op⟩ := inside P (by simp)
  obtain ⟨R',orr⟩ := inside R (by simp)
  obtain ⟨S,oS⟩ := inside a.tree (by simp)
  obtain ⟨p',hp⟩ := inside a.p (by simp)
  obtain ⟨x,hx⟩ := inside a.x (by simp)
  obtain ⟨f,hf⟩ := inside a.f (by simp)
  obtain ⟨g,hg⟩ := inside a.g (by simp)
  obtain ⟨β,hβ⟩ := inside a.β (by simp)
  obtain ⟨y,hy⟩ := inside a.y (by simp)
  obtain ⟨d,eqd⟩ := inside δ (by simp)
  obtain ⟨Y',eqa⟩ := inside Y (by simp)
  obtain ⟨Q',eqq⟩ := inside Q₀ (by simp)
  obtain ⟨T',eqt⟩ := inside T₀ (by simp)
  obtain ⟨D',eqy⟩ := inside D (by simp)
  obtain ⟨ν',equ⟩ := inside ν (by simp)
  let q : Packet F.W := ⟨S,p',x,f,g,β,y⟩
  have align : q.map F.π = a.map F.μ := by
    simp only [q,Packet.map,oS,hp,hx,hf,hg,hβ,hy]
  obtain ⟨nw,nl,nc,step,below⟩ := F.pull_horizon C eqd hw lim wl cof sd dl
  obtain ⟨xe,re,fail⟩ := F.pull_fault C eqd φ a q align eqc eqa eqq eqt eqy equ ex rp mark
  have low := pull_levy C F.cw F.cn F.diag F.ground F.omega F.height op oa orr high
  obtain ⟨gen,e,U,base,star,id⟩ := F.realize nw nl.1 (cofinal_of_woodins F.cw nc) low
  obtain ⟨i,ci⟩ := Classical.axiomOfChoice (gval_exists_l (ZFC.models_zf_l F.cw) gen)
  obtain ⟨H,orig,j,U',b',ground,origR,sat⟩ := start
  have witness := (F.transfer_packet ψ q C hw lim.1 (cofinal_of_woodins C cof)
    high orig op orr low a align j ground i ci U' U origR star l b').mp sat
  exact F.refute_marked ψ q s step below nw nl nc low gen e base i ci star id
    l works witness φ sign xe re fail

include hw lim wl cof high works start sd dl in
theorem tower_sentence :
    Formula.satisfies (((args5 a).push w).push δ)
      (issue30Tower_m (issue30VirtualReadSchema ψ)) := by
  apply (Formula.satisfies_conj_iff _ _ _).mpr
  exact ⟨(issue30NoFault_sat_l C _ _ _ _).mpr
    (no_fault C hw lim wl cof ψ high l a works start sd dl _ (.inl rfl)),
    (issue30NoFault_sat_l C _ _ _ _).mpr
    (no_fault C hw lim wl cof ψ high l a works start sd dl _ (.inr rfl))⟩

#print axioms condition_at_limit
#print axioms no_fault
#print axioms tower_sentence
end UltimateL.Intro.WeakCollapse.Steel66
