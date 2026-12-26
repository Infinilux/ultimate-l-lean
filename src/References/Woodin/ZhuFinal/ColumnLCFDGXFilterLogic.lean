import ColumnLCFDGXFilter
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem cc_add_one {w D U F A:M.Domain}
    (hw:M.IsOmega w) (cc:FilterZF.Cc_d w D U)
    (ff:M.IsSetFunctionFromTo I F w U) (au:M.mem A U):
    ∃i,M.mem i D∧M.mem i A∧∀n B,M.mem n w→Rd_entry_d n B F→M.mem i B:=by
  obtain ⟨L,H,turns⟩:=turns_exist Z hw
  obtainₛ (point) G,gf,gr:=⟪n∈w ↦ B∈U |
    (∃j∈w,rd_entry0_sat_l(j,n,L)∧rd_entry0_sat_l(j,B,F))∨
    (∃j∈w,rd_entry0_sat_l(j,n,H)∧B=A)⟫ using I
  case value =>
    intro n nw
    obtain ⟨j,jw,jn|jn⟩:=turns.cover n nw
    · obtain ⟨B,bu,jb⟩:=ff.2.2 j jw
      refine ⟨B,bu,.inl ⟨j,jw,jn,jb⟩,?_⟩
      rintro B' (⟨k,_,kn,kb⟩|⟨k,_,kn,be⟩)
      · obtain rfl:=turns.left.2 j k n jn kn
        exact ff.1.2 j B B' jb kb
      · exact (turns.odd k n kn (turns.even j n jn)).elim
    · refine ⟨A,au,.inr ⟨j,jw,jn,rfl⟩,?_⟩
      rintro B' (⟨k,_,kn,kb⟩|⟨k,_,kn,be⟩)
      · exact (turns.odd j n jn (turns.even k n kn)).elim
      · exact be.symm
  obtain ⟨i,id',all⟩:=cc G (fn0_of_function_l K gf)
  obtain ⟨z,_,zw⟩:=hw.1.1
  obtain ⟨n,nw,zn⟩:=turns.right.1.2.2 z zw
  refine ⟨i,id',all n A nw ((gr n A).mpr ⟨nw,.inr ⟨z,zw,zn,rfl⟩⟩),?_⟩
  intro j B jw jb
  obtain ⟨k,kw,jk⟩:=turns.left.1.2.2 j jw
  exact all k B kw ((gr k B).mpr ⟨kw,.inl ⟨j,jw,jk,jb⟩⟩)

theorem gx_filter_logic {w D U:M.Domain}
    (hw:M.IsOmega w) (cc:FilterZF.Cc_d w D U)
    (sub:∀A,M.mem A U→M.MemberSubset A D) (top:M.mem D U)
    (dec:∀A B,M.MemberSubset A D→(∀i,M.mem i B↔M.mem i D∧¬M.mem i A)→M.mem A U∨M.mem B U):
    Maximal_d D U∧
      ∀F,M.IsSetFunctionFromTo I F w U→∃A,M.mem A U∧
        ∀i,M.mem i A↔M.mem i D∧∀n B,M.mem n w→Rd_entry_d n B F→M.mem i B:=by
  have proper:Proper_d U:=by
    intro A au
    obtain ⟨F,ff,fr⟩:=ZF.exists_constantFunction Z I (source:=w) au
    obtain ⟨i,id',all⟩:=cc F (fn0_of_function_l K ff)
    obtain ⟨z,_,zw⟩:=hw.1.1
    exact ⟨i,all z A zw ((fr z A).mpr ⟨zw,rfl⟩)⟩
  have closure F (ff:M.IsSetFunctionFromTo I F w U):
      ∃A,M.mem A U∧∀i,M.mem i A↔M.mem i D∧
        ∀n B,M.mem n w→Rd_entry_d n B F→M.mem i B:=by
    obtainₛ A,ar:=⟪i∈D | ∀n B,n∈w→rd_entry0_sat_l(n,B,F)→i∈B⟫
    obtainₛ B,br:=⟪i∈D | i∉A⟫
    rcases dec A B (fun i ia=>((ar i).mp ia).1) br with au|bu
    · exact ⟨A,au,ar⟩
    · obtain ⟨i,id',ib,all⟩:=cc_add_one C hw cc ff bu
      exact (((br i).mp ib).2 ((ar i).mpr ⟨id',all⟩)).elim
  have up A B (au:M.mem A U) (ab:M.MemberSubset A B) (bd:M.MemberSubset B D):M.mem B U:=by
    obtainₛ C',cr:=⟪i∈D | i∉B⟫
    rcases dec B C' bd cr with bu|cu
    · exact bu
    · obtain ⟨F,ff,fr⟩:=ZF.exists_constantFunction Z I (source:=w) au
      obtain ⟨i,id',ic,all⟩:=cc_add_one C hw cc ff cu
      obtain ⟨z,_,zw⟩:=hw.1.1
      exact (((cr i).mp ic).2 (ab i (all z A zw ((fr z A).mpr ⟨zw,rfl⟩)))).elim
  have meet A B (au:M.mem A U) (bu:M.mem B U):∃C',M.mem C' U∧M.MemberSubset C' A∧M.MemberSubset C' B:=by
    obtain ⟨F,ff,_,⟨i,iw,ia⟩,⟨j,jw,jb⟩⟩:=binary_track_exists Z hw au bu
    obtain ⟨C',cu,cr⟩:=closure F ff
    exact ⟨C',cu,fun k kc=>((cr k).mp kc).2 i A iw ia,fun k kc=>((cr k).mp kc).2 j B jw jb⟩
  exact ⟨maximal_of_decides_d K ⟨sub,top,up,meet⟩ proper dec,closure⟩

#print axioms cc_add_one
#print axioms gx_filter_logic
end UltimateL.RouteCol.LCFD
