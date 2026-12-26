import UltimateL_WoodinGHHfRead

/-! The final position of a nonempty enumeration is unique. Finite
transitive sets have a total enumeration with any prescribed last value. -/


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
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}

include Z in
theorem gh_hf_unique (hw : M.IsOmega w) (num : Gs_index_d w T E)
    (hx : GhHfLabel w T E B o x k) (hy : GhHfLabel w T E B o y k) : x = y := by
  obtain ⟨s,st,sk,l,lw,f,_,run,i,il,top,ix⟩ := hx
  obtain ⟨t,tt,tk,m,_,g,_,run',j,jm,last,jy⟩ := hy
  have same := num.2 s st t tt k (num.1.bound_l sk).2 sk tk
  subst t
  have eq := (fn0_function_l K run.1).2.1.eq Z.1 (fn0_function_l K run'.1).2.1
  subst m
  have ol := (hw.isOrdinal K).mem lw
  rcases KP.ordinal_trichotomy_l K (ol.mem il) (ol.mem jm) with e|lt|gt
  · subst j
    exact (fn0_function_l K run'.2.1).1.2 i x y (gh_hf_agree Z num run run' ix) jy
  · exact (top j jm lt).elim
  exact (last i il gt).elim

theorem gh_hf_last (hw : M.IsOmega w) (fin : Finite_d J w A) (xa : M.mem x A) :
    ∃ l h, M.mem l w ∧ Fn0_d l A h ∧ (∀ y, M.mem y A → ∃ j, M.mem j l ∧ Rd_entry_d j y h) ∧
      ∃ i, M.mem i l ∧ (∀ j, M.mem j l → ¬ M.mem i j) ∧ Rd_entry_d i x h := by
  obtain ⟨n,nw,G,inj⟩ := fin
  obtain ⟨l,suc,lw⟩ := hw.1.2 n nw
  obtainₛ (point) h,fn,read := ⟪i ∈ l ↦ y ∈ A | rd_entry0_sat_l(y,i,G) ∨
    ((¬ ∃ z ∈ A, rd_entry0_sat_l(z,i,G)) ∧ GhEqual(y,x))⟫ using J
  case value =>
    intro i _
    by_cases pos : ∃ z, M.mem z A ∧ Rd_entry_d z i G
    · obtain ⟨z,za,zi⟩ := pos
      exact ⟨z,za,.inl zi,fun y e => inj.2 z y i zi (e.resolve_right (fun no => no.1 ⟨z,za,zi⟩))⟩
    exact ⟨x,xa,.inr ⟨pos,rfl⟩,fun y e =>
      (e.resolve_left (fun yi => pos ⟨y,inj.1.input_mem_of_pairMember yi,yi⟩)).2.symm⟩
  have ol := (hw.isOrdinal K).mem lw
  refine ⟨l,h,lw,fn0_of_function_l K fn,?_,n,suc.predecessor_mem,?_,?_⟩
  · intro y ya
    obtain ⟨j,jn,yj⟩ := inj.1.2.2 y ya
    have jl := ol.transitive n suc.predecessor_mem j jn
    exact ⟨j,jl,(read j y).mpr ⟨jl,.inl yj⟩⟩
  · intro j jl nj
    rcases (suc j).mp jl with jn|same
    · exact KP.mem_irrefl_d K n ((ol.mem suc.predecessor_mem).transitive j jn n nj)
    exact KP.mem_irrefl_d K n ((same n).mp nj)
  exact (read n x).mpr ⟨suc.predecessor_mem,.inr ⟨fun ⟨_,_,h⟩ =>
    KP.mem_irrefl_d K n (inj.1.output_mem_of_pairMember h),rfl⟩⟩

#print axioms gh_hf_unique
#print axioms gh_hf_last
end UltimateL.Intro.RankMarker
