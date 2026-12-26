import UltimateL_RQWordDescent

/-! # Acceptance by measures indexed by the finite words

No tree labelling, predecessor, common support or ordinal comparison is
part of the input. A single graph assigns the same measure to every
occurrence of a prefix, including across different reals.
-/
namespace UltimateL.Sealing.Measure.Word
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w P Y p Q S G R T L J : M.Domain}

variable {A κ H : M.Domain}

/-- Homogeneity in the varying-power convention. The graph is internal.
The towers N must read that graph at every prefix, even on rejected reals. -/
def Homogeneous (w R A κ : M.Domain) : Prop :=
  ∃ P H S G, (∀ s, M.mem s H ↔ ∃ k, M.mem k w ∧ Fn0_d k w s) ∧
    Fn0_d H S G ∧
    (∀ k s μ, M.mem k w → Fn0_d k w s → Rd_entry_d s μ G →
      ∃ X, Rq_words_d k P X ∧ FilterZF.Maximal_d (ℳ := M) X μ ∧ Ed_complete_d κ X μ) ∧
    ∀ x, M.mem x R → ∃ N, Fn0_d w S N ∧
      (∀ k s μ, M.mem k w → Fn0_d k w s → M.MemberSubset s x →
        Rd_entry_d s μ G → Rd_entry_d k μ N) ∧
      Td_coherent_tower_d P N ∧ (M.mem x A ↔ Rq_thread_complete_d w P N)

include Z in
theorem lift_graph (labels : Labels (M := M) w Q)
    (tag : TaggedPrefix (M := M) w P Y p)
    (pref : ∀ s, M.mem s H ↔ ∃ k, M.mem k w ∧ Fn0_d k w s)
    (fg : Fn0_d H S G)
    (good : ∀ k s μ, M.mem k w → Fn0_d k w s → Rd_entry_d s μ G →
      ∃ X, Rq_words_d k P X ∧ FilterZF.Maximal_d (ℳ := M) X μ ∧ CompleteOn (M := M) T μ) :
    ∃ B F, Fn0_d w B F ∧
      (∀ i ν, Rd_entry_d i ν F → FilterZF.Maximal_d (ℳ := M) Y ν ∧ CompleteOn (M := M) T ν) ∧
      ∀ i ν k s μ, Rd_entry_d i ν F → M.mem k w → Fn0_d k w s → Rd_entry_d i s Q →
        Rd_entry_d s μ G → LiftRow (M := M) P Y k μ ν := by
  obtain ⟨_,fq⟩ := labels.1
  obtain ⟨U,pow⟩ := ZF.exists_powerSet Z Y
  obtain ⟨B,bound⟩ := ZF.exists_powerSet Z U
  obtainₛ (point) F,fn,law := ⟪i ∈ w ↦ ν ∈ B |
    ∃ s k μ, rd_entry0_sat_l(i,s,Q) ∧ k ∈ w ∧ fn0_sat_l(k,w,s) ∧
    rd_entry0_sat_l(s,μ,G) ∧ LiftRow(P,Y,k,μ,ν)⟫ using I
  case value =>
    intro i hi
    obtain ⟨s,_,is'⟩ := fq.2.1 i hi
    obtain ⟨k,hk,fs⟩ := (labels.2.1 s).mpr ⟨i,hi,is'⟩
    obtain ⟨μ,_,sm⟩ := fg.2.1 s ((pref s).mpr ⟨k,hk,fs⟩)
    obtain ⟨X,ws,u,c⟩ := good k s μ hk fs sm
    obtain ⟨ν,h,v,_⟩ := lift_exists Z tag hk ws u c
    refine ⟨ν,(bound ν).mpr (fun D hd => (pow D).mpr (v.1.1 D hd)),⟨s,k,μ,is',hk,fs,sm,h⟩,?_⟩
    rintro ν' ⟨t,l,ρ,it,_,ft,tr,h'⟩
    obtain rfl := unique_edge fq it is'
    obtain rfl := ft.domain_eq_l Z.1 fs
    obtain rfl := unique_edge fg tr sm
    exact h.unique Z h'
  refine ⟨B,F,fn0_of_function_l K fn,?_,?_⟩
  · intro i ν e
    obtain ⟨_,s,k,μ,_,hk,fs,sm,h⟩ := (law i ν).mp e
    obtain ⟨X,ws,u,c⟩ := good k s μ hk fs sm
    obtain ⟨ν',h',v⟩ := lift_exists Z tag hk ws u c
    exact h'.unique Z h ▸ v
  · intro i ν k s μ e _ fs is' sm
    obtain ⟨_,t,l,ρ,it,_,ft,tr,h⟩ := (law i ν).mp e
    obtain rfl := unique_edge fq it is'
    obtain rfl := ft.domain_eq_l Z.1 fs
    obtain rfl := unique_edge fg tr sm
    exact h

variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "IC" => kp_pair_l (ZF.modelsKP ZC)

/-- Produce a Steel representation at any test T covered by the available
degree of completeness. The temporary set D is separated from R using
the constructed graph alone. Its equality on reals with A is proved by
translating rank tables in both directions. -/
theorem Homogeneous.represents (real : Baire_d IC w R) (wk : M.mem w κ)
    (down : ∀ X μ, FilterZF.Maximal_d (ℳ := M) X μ → Ed_complete_d κ X μ →
      CompleteOn (M := M) T μ)
    (hom : Homogeneous (M := M) w R A κ) :
    Represents (M := M) w R A T := by
  let Z := ZC
  obtain ⟨P,H,S,G,pref,fg,good,paths⟩ := hom
  obtain ⟨Q,labels⟩ := labels_exists_of_isOmega Z real.1
  obtain ⟨Y,p,fp,tag⟩ := exists_tagged_prefix Z real.1 P
  obtain ⟨B,F,ff,rows,lift⟩ := lift_graph Z labels tag pref fg (T := T) (by
    intro k s μ hk fs sm
    obtain ⟨X,ws,u,c⟩ := good k s μ hk fs sm
    exact ⟨X,ws,u,down X μ u c⟩)
  have proj : ∀ x, M.mem x R → ∀ i j ν ρ, Rd_entry_d i ν F → Rd_entry_d j ρ F →
      Step (M := M) Q x i j → Projects (M := M) ν ρ p := by
    intro x hx i j ν ρ e e' step
    obtain ⟨s,t,is',jt,st,tx,_⟩ := id step
    obtain ⟨k,hk,fs⟩ := (labels.2.1 s).mpr ⟨i,(ff.bound_l e).1,is'⟩
    obtain ⟨l,hl,ft⟩ := (labels.2.1 t).mpr ⟨j,(ff.bound_l e').1,jt⟩
    have succ := step.length_succ Z real.1 labels is' jt hk hl fs ft
    obtain ⟨μ,_,sm⟩ := fg.2.1 s ((pref s).mpr ⟨k,hk,fs⟩)
    obtain ⟨σ,_,ts⟩ := fg.2.1 t ((pref t).mpr ⟨l,hl,ft⟩)
    obtain ⟨N,_,path,coh,_⟩ := paths x hx
    have pr := coh k l μ σ (path k s μ hk fs (fun z hz => tx _ (st z hz)) sm)
      (path l t σ hl ft tx ts) (fun z hz => (succ z).mpr (.inl hz))
    obtain ⟨X,ws,v,_⟩ := good l t σ hl ft ts
    exact projects Z tag hk hl succ (lift i ν k s μ e hk fs is' sm)
      (lift j ρ l t σ e' hl ft jt ts) pr ws v
  obtainₛ D,law := ⟪x ∈ R | ¬ BadBranch(w,Y,Q,p,F,x)⟫
  let d : RQNodeData (M := M) w R D T :=
    ⟨Y,Q,p,B,F,labels,fp,chosenMeasure ff,ff,chosenMeasure_edge ff,
      fun i => rows _ _ (chosenMeasure_edge ff i),
      fun x hx i j => proj x hx _ _ _ _ (chosenMeasure_edge ff i) (chosenMeasure_edge ff j),
      fun x hx => (law x).trans ⟨And.right,fun h => ⟨hx,h⟩⟩⟩
  obtain ⟨m⟩ := d.buildInternalLabelMaps Z
  refine ⟨Y,Q,p,B,F,labels,fp,ff,rows,proj,?_⟩
  intro x hx
  obtain ⟨N,fn,path,coh,test⟩ := paths x hx
  have tower : Rq_measure_tower_d w P S N := by
    refine ⟨fn,coh,?_⟩
    intro k μ km
    have hk := (fn.bound_l km).1
    have fx := (real.2 x).mp hx
    obtain ⟨s,fs,cut,_⟩ := ds_prefix_l IC Z real.1 fx hk
    have fs' := fn0_of_function_l (ZF.modelsKP Z) fs
    obtain ⟨σ,_,ss⟩ := fg.2.1 s ((pref s).mpr ⟨k,hk,fs'⟩)
    obtain rfl := unique_edge fn km (path k s σ hk fs' ((ds_restrict_iff_l IC fs fx.1).mp cut) ss)
    obtain ⟨X,ws,u,c⟩ := good k s μ hk fs' ss
    exact ⟨X,ws,u,ed_countable_l wk u.2.1 c⟩
  obtain ⟨tw⟩ := m.buildRealTower Z real d hx
  refine test.trans (thread_iff_no_bad tw C real hx (P := P) tag tower ?_)
  intro k i μ ν ki km iv
  obtain ⟨s,ks,si⟩ := (tw.labelTower_spec _ _).mp ki
  obtain ⟨hk,fs,sx⟩ := (tw.prefix_spec _ _).mp ks
  obtain ⟨σ,_,ss⟩ := fg.2.1 s ((pref s).mpr ⟨k,hk,fs⟩)
  obtain rfl := unique_edge fn km (path k s σ hk fs sx ss)
  exact lift i ν k s μ iv hk fs ((m.label_spec _ _).mp si).2 ss

end UltimateL.Sealing.Measure.Word
