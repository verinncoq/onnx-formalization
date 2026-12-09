(* This file was generated automatically by ProtobufConverter *)

From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List. Import ListNotations.
From ONNXFormalization.ProtobufDatatypes Require Export float.
From ONNXFormalization.ProtobufDatatypes Require Export int.
From ONNXFormalization.ProtobufDatatypes Require Export bytes.


Inductive Version :=
| _START_VERSION
| IR_VERSION_2017_10_10
| IR_VERSION_2017_10_30
| IR_VERSION_2017_11_3
| IR_VERSION_2019_1_22
| IR_VERSION_2019_3_18
| IR_VERSION_2019_9_19
| IR_VERSION_2020_5_8
| IR_VERSION_2021_7_30
| IR_VERSION_2023_5_5
| IR_VERSION_2024_3_25
| IR_VERSION
.

Module IntIntListEntryProto. Inductive IntIntListEntryProto := constructor {
key : option int64;
value : list int64;
}. End IntIntListEntryProto. Abbreviation IntIntListEntryProto := IntIntListEntryProto.IntIntListEntryProto.

Module dim_SimpleShardedDimProto. Inductive dim_SimpleShardedDimProto :=
| dim_value: int64 -> dim_SimpleShardedDimProto
| dim_param: string -> dim_SimpleShardedDimProto
.
End dim_SimpleShardedDimProto. Abbreviation dim_SimpleShardedDimProto := dim_SimpleShardedDimProto.dim_SimpleShardedDimProto.

Module SimpleShardedDimProto. Inductive SimpleShardedDimProto := constructor {
SimpleShardedDimProto_dim_SimpleShardedDimProto : option dim_SimpleShardedDimProto;
num_shards : option int64;
}. End SimpleShardedDimProto. Abbreviation SimpleShardedDimProto := SimpleShardedDimProto.SimpleShardedDimProto.

Module DeviceConfigurationProto. Inductive DeviceConfigurationProto := constructor {
name : option string;
num_devices : option int32;
device : list string;
}. End DeviceConfigurationProto. Abbreviation DeviceConfigurationProto := DeviceConfigurationProto.DeviceConfigurationProto.

Module StringStringEntryProto. Inductive StringStringEntryProto := constructor {
key : option string;
value : option string;
}. End StringStringEntryProto. Abbreviation StringStringEntryProto := StringStringEntryProto.StringStringEntryProto.

Module TensorAnnotation. Inductive TensorAnnotation := constructor {
tensor_name : option string;
quant_parameter_tensor_names : list StringStringEntryProto;
}. End TensorAnnotation. Abbreviation TensorAnnotation := TensorAnnotation.TensorAnnotation.

Inductive DataType_TensorProto :=
| UNDEFINED_TensorProto
| FLOAT_TensorProto
| UINT8_TensorProto
| INT8_TensorProto
| UINT16_TensorProto
| INT16_TensorProto
| INT32_TensorProto
| INT64_TensorProto
| STRING_TensorProto
| BOOL_TensorProto
| FLOAT16_TensorProto
| DOUBLE_TensorProto
| UINT32_TensorProto
| UINT64_TensorProto
| COMPLEX64_TensorProto
| COMPLEX128_TensorProto
| BFLOAT16_TensorProto
| FLOAT8E4M3FN_TensorProto
| FLOAT8E4M3FNUZ_TensorProto
| FLOAT8E5M2_TensorProto
| FLOAT8E5M2FNUZ_TensorProto
| UINT4_TensorProto
| INT4_TensorProto
| FLOAT4E2M1_TensorProto
.

Module Segment_TensorProto. Inductive Segment_TensorProto := constructor {
begin : option int64;
Segment_TensorProto_end : option int64;
}. End Segment_TensorProto. Abbreviation Segment_TensorProto := Segment_TensorProto.Segment_TensorProto.

Inductive DataLocation_TensorProto :=
| DEFAULT_TensorProto
| EXTERNAL_TensorProto
.

Module TensorProto. Inductive TensorProto := constructor {
dims : list int64;
data_type : option int32;
segment : option Segment_TensorProto;
float_data : list float32;
int32_data : list int32;
string_data : list bytes;
int64_data : list int64;
name : option string;
doc_string : option string;
raw_data : option bytes;
external_data : list StringStringEntryProto;
data_location : option DataLocation_TensorProto;
double_data : list float64;
uint64_data : list uint64;
metadata_props : list StringStringEntryProto;
}. End TensorProto. Abbreviation TensorProto := TensorProto.TensorProto.

Module SparseTensorProto. Inductive SparseTensorProto := constructor {
values : option TensorProto;
indices : option TensorProto;
dims : list int64;
}. End SparseTensorProto. Abbreviation SparseTensorProto := SparseTensorProto.SparseTensorProto.

Module value_Dimension_TensorShapeProto. Inductive value_Dimension_TensorShapeProto :=
| dim_value: int64 -> value_Dimension_TensorShapeProto
| dim_param: string -> value_Dimension_TensorShapeProto
.
End value_Dimension_TensorShapeProto. Abbreviation value_Dimension_TensorShapeProto := value_Dimension_TensorShapeProto.value_Dimension_TensorShapeProto.

Module Dimension_TensorShapeProto. Inductive Dimension_TensorShapeProto := constructor {
Dimension_TensorShapeProto_value_Dimension_TensorShapeProto : option value_Dimension_TensorShapeProto;
denotation : option string;
}. End Dimension_TensorShapeProto. Abbreviation Dimension_TensorShapeProto := Dimension_TensorShapeProto.Dimension_TensorShapeProto.

Module TensorShapeProto. Inductive TensorShapeProto := constructor {
dim : list Dimension_TensorShapeProto;
}. End TensorShapeProto. Abbreviation TensorShapeProto := TensorShapeProto.TensorShapeProto.

Module Tensor_TypeProto. Inductive Tensor_TypeProto := constructor {
elem_type : option int32;
shape : option TensorShapeProto;
}. End Tensor_TypeProto. Abbreviation Tensor_TypeProto := Tensor_TypeProto.Tensor_TypeProto.

Module Sequence_TypeProto. Inductive Sequence_TypeProto := constructor {
elem_type : option string;
}. End Sequence_TypeProto. Abbreviation Sequence_TypeProto := Sequence_TypeProto.Sequence_TypeProto.

Module Map_TypeProto. Inductive Map_TypeProto := constructor {
key_type : option int32;
value_type : option string;
}. End Map_TypeProto. Abbreviation Map_TypeProto := Map_TypeProto.Map_TypeProto.

Module Optional_TypeProto. Inductive Optional_TypeProto := constructor {
elem_type : option string;
}. End Optional_TypeProto. Abbreviation Optional_TypeProto := Optional_TypeProto.Optional_TypeProto.

Module SparseTensor_TypeProto. Inductive SparseTensor_TypeProto := constructor {
elem_type : option int32;
shape : option TensorShapeProto;
}. End SparseTensor_TypeProto. Abbreviation SparseTensor_TypeProto := SparseTensor_TypeProto.SparseTensor_TypeProto.

Module value_TypeProto. Inductive value_TypeProto :=
| tensor_type: Tensor_TypeProto -> value_TypeProto
| sequence_type: Sequence_TypeProto -> value_TypeProto
| map_type: Map_TypeProto -> value_TypeProto
| optional_type: Optional_TypeProto -> value_TypeProto
| sparse_tensor_type: SparseTensor_TypeProto -> value_TypeProto
.
End value_TypeProto. Abbreviation value_TypeProto := value_TypeProto.value_TypeProto.

Module TypeProto. Inductive TypeProto := constructor {
TypeProto_value_TypeProto : option value_TypeProto;
denotation : option string;
}. End TypeProto. Abbreviation TypeProto := TypeProto.TypeProto.

Module OperatorSetIdProto. Inductive OperatorSetIdProto := constructor {
domain : option string;
version : option int64;
}. End OperatorSetIdProto. Abbreviation OperatorSetIdProto := OperatorSetIdProto.OperatorSetIdProto.

Inductive OperatorStatus :=
| EXPERIMENTAL
| STABLE
.

Inductive AttributeType_AttributeProto :=
| UNDEFINED_AttributeProto
| FLOAT_AttributeProto
| INT_AttributeProto
| STRING_AttributeProto
| TENSOR_AttributeProto
| GRAPH_AttributeProto
| SPARSE_TENSOR_AttributeProto
| TYPE_PROTO_AttributeProto
| FLOATS_AttributeProto
| INTS_AttributeProto
| STRINGS_AttributeProto
| TENSORS_AttributeProto
| GRAPHS_AttributeProto
| SPARSE_TENSORS_AttributeProto
| TYPE_PROTOS_AttributeProto
.

Module AttributeProto. Inductive AttributeProto := constructor {
name : option string;
ref_attr_name : option string;
doc_string : option string;
type : option AttributeType_AttributeProto;
f : option float32;
i : option int64;
s : option bytes;
t : option TensorProto;
sparse_tensor : option SparseTensorProto;
tp : option TypeProto;
floats : list float32;
ints : list int64;
strings : list bytes;
tensors : list TensorProto;
sparse_tensors : list SparseTensorProto;
type_protos : list TypeProto;
}. End AttributeProto. Abbreviation AttributeProto := AttributeProto.AttributeProto.

Module ValueInfoProto. Inductive ValueInfoProto := constructor {
name : option string;
type : option TypeProto;
doc_string : option string;
metadata_props : list StringStringEntryProto;
}. End ValueInfoProto. Abbreviation ValueInfoProto := ValueInfoProto.ValueInfoProto.

Module ShardedDimProto. Inductive ShardedDimProto := constructor {
axis : option int64;
simple_sharding : list SimpleShardedDimProto;
}. End ShardedDimProto. Abbreviation ShardedDimProto := ShardedDimProto.ShardedDimProto.

Module ShardingSpecProto. Inductive ShardingSpecProto := constructor {
tensor_name : option string;
device : list int64;
index_to_device_group_map : list IntIntListEntryProto;
sharded_dim : list ShardedDimProto;
}. End ShardingSpecProto. Abbreviation ShardingSpecProto := ShardingSpecProto.ShardingSpecProto.

Module NodeDeviceConfigurationProto. Inductive NodeDeviceConfigurationProto := constructor {
configuration_id : option string;
sharding_spec : list ShardingSpecProto;
pipeline_stage : option int32;
}. End NodeDeviceConfigurationProto. Abbreviation NodeDeviceConfigurationProto := NodeDeviceConfigurationProto.NodeDeviceConfigurationProto.

Module NodeProto. Inductive NodeProto := constructor {
input : list string;
output : list string;
name : option string;
op_type : option string;
domain : option string;
overload : option string;
attribute : list AttributeProto;
doc_string : option string;
metadata_props : list StringStringEntryProto;
device_configurations : list NodeDeviceConfigurationProto;
}. End NodeProto. Abbreviation NodeProto := NodeProto.NodeProto.

Module GraphProto. Inductive GraphProto := constructor {
node : list NodeProto;
name : option string;
initializer : list TensorProto;
sparse_initializer : list SparseTensorProto;
doc_string : option string;
input : list ValueInfoProto;
output : list ValueInfoProto;
value_info : list ValueInfoProto;
quantization_annotation : list TensorAnnotation;
metadata_props : list StringStringEntryProto;
}. End GraphProto. Abbreviation GraphProto := GraphProto.GraphProto.

Module FunctionProto. Inductive FunctionProto := constructor {
name : option string;
input : list string;
output : list string;
attribute : list string;
attribute_proto : list AttributeProto;
node : list NodeProto;
doc_string : option string;
opset_import : list OperatorSetIdProto;
domain : option string;
overload : option string;
value_info : list ValueInfoProto;
metadata_props : list StringStringEntryProto;
}. End FunctionProto. Abbreviation FunctionProto := FunctionProto.FunctionProto.

Module TrainingInfoProto. Inductive TrainingInfoProto := constructor {
initialization : option GraphProto;
algorithm : option GraphProto;
initialization_binding : list StringStringEntryProto;
update_binding : list StringStringEntryProto;
}. End TrainingInfoProto. Abbreviation TrainingInfoProto := TrainingInfoProto.TrainingInfoProto.

Module ModelProto. Inductive ModelProto := constructor {
ir_version : option int64;
opset_import : list OperatorSetIdProto;
producer_name : option string;
producer_version : option string;
domain : option string;
model_version : option int64;
doc_string : option string;
graph : option GraphProto;
metadata_props : list StringStringEntryProto;
training_info : list TrainingInfoProto;
functions : list FunctionProto;
configuration : list DeviceConfigurationProto;
}. End ModelProto. Abbreviation ModelProto := ModelProto.ModelProto.
